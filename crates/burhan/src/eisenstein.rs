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
use crate::recorder::{
    add_congr, all_elim, all_intro, and_elim_left, and_elim_right, and_intro, assume, eval_lit,
exists_elim, exists_intro, false_elim, imp_elim, imp_intro, induction, le_elim, le_intro,
    mul_congr, or_elim, or_intro_left, or_intro_right, refl, succ_add_ax, succ_congr, succ_inj,
    succ_lit, succ_mul_ax, succ_ne_zero, sym, trans, z_elim, z_intro, zero_add_ax,
};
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
pub const FOUR_NORM_SCRIPT: &str =
    "script 1\ngoal: forall v. forall k. (4 * ((k * k) + ((v + k) * v))) = ((((v + k) + v) * ((v + k) + v)) + (3 * (k * k)))\nsteps:\n  intros\n  identity\n";


/// `((v+k)+v)*((v+k)+v) = 4*(v*v + v*k) + k*k`: the square of the sum, with the
/// numeral work done by `four_at`.
///
/// The right-hand side of `4(u² − uv + v²) = (u+v)² + 3(u−v)²` at `u = v + k`.
pub const SUM_SQUARE_AT_SCRIPT: &str =
    "script 1\ngoal: forall v. forall k. (((v + k) + v) * ((v + k) + v)) = ((4 * ((v * v) + (v * k))) + (k * k))\nsteps:\n  intros\n  identity\n";



/// `3*x = (x+x) + x`: the numeral three is two plus one.
pub const THREE_AT_SCRIPT: &str =
    "script 1\ngoal: forall x. (3 * x) = ((x + x) + x)\nsteps:\n  intros\n  identity\n";


/// `(x+x)*(x+x) = 4*(x*x)`: the square of a double is four times the square.
///
/// The two coordinates of a point are each at most half the bound, so the bound
/// on a coordinate is stated at its double; a bound on a square then has to read
/// the doubled coordinate's square as four squares, and this is that step.
pub const DOUBLE_SQUARE_SCRIPT: &str =
    "script 1\ngoal: forall x. ((x + x) * (x + x)) = (4 * (x * x))\nsteps:\n  intros\n  identity\n";


/// `(x+x)*(y+y) = 4*(x*y)`: a double times a double is four times the product.
///
/// The cross term `u*v` of the form is bounded by the product of the two
/// doubled coordinates, and this is the step that reads that product back as
/// four times `u*v`.
pub const DOUBLE_MUL_SCRIPT: &str =
    "script 1\ngoal: forall x. forall y. ((x + x) * (y + y)) = (4 * (x * y))\nsteps:\n  intros\n  identity\n";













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
pub const TWICE_THREE_SCRIPT: &str =
    "script 1\ngoal: forall x. ((3 * x) + (3 * x)) = (6 * x)\nsteps:\n  intros\n  identity\n";


/// `3*(ad+bc)² = 3a²d² + 6abcd + 3b²c²`: the cross square of the identity with its
/// coefficient carried through and its two middle terms added together.
pub const CROSS_SIX_SCRIPT: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. (3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))) = (((3 * ((a * d) * (a * d))) + (3 * ((b * c) * (a * d)))) + ((3 * ((a * d) * (b * c))) + (3 * ((b * c) * (b * c)))))\nsteps:\n  intros\n  identity\n";


/// `(x*y)*(z*w) = (x*z)*(y*w)`: `y` and `z` trade places across the two halves.
///
/// Five steps and nothing else moves: `z` is brought inside the first half, traded
/// with `y`, and taken back out.
pub const REGROUP_SCRIPT: &str =
    "script 1\ngoal: forall x. forall y. forall z. forall w. ((x * y) * (z * w)) = ((x * z) * (y * w))\nsteps:\n  intros\n  identity\n";


/// `(a*a)*(3*(d*d)) = 3*((a*a)*(d*d))`: the coefficient three comes out of the
/// right factor.
pub const PULL_THREE_SCRIPT: &str =
    "script 1\ngoal: forall a. forall d. ((a * a) * (3 * (d * d))) = (3 * ((a * a) * (d * d)))\nsteps:\n  intros\n  identity\n";


/// `(3*(b*b))*(3*(d*d)) = 9*((b*d)*(b*d))`: the two threes make a nine, and the
/// two squares of a product are the square of the product.
pub const PULL_NINE_SCRIPT: &str =
    "script 1\ngoal: forall b. forall d. ((3 * (b * b)) * (3 * (d * d))) = (9 * ((b * d) * (b * d)))\nsteps:\n  intros\n  identity\n";


/// The left side of the identity, carried to one shape: five terms,
/// `a²c² + 3(b²c²) + 3(a²d²) + 9(bd)² + 6abcd`.
pub const BRAHMA_LEFT_NORM_SCRIPT: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. ((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) + (6 * ((a * b) * (c * d)))) = (((((a * a) * (c * c)) + (3 * ((b * b) * (c * c)))) + ((3 * ((a * a) * (d * d))) + (9 * ((b * d) * (b * d))))) + (6 * ((a * b) * (c * d))))\nsteps:\n  intros\n  identity\n";



/// The right side of the identity, carried to the left side's five terms.
pub const BRAHMA_RIGHT_NORM_SCRIPT: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. ((((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c))))) = ((((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))) + (((3 * ((a * a) * (d * d))) + (6 * ((a * b) * (c * d)))) + (3 * ((b * b) * (c * c)))))\nsteps:\n  intros\n  identity\n";


/// The closed Brahmagupta identity:
/// `(a²+3b²)(c²+3d²) + 6abcd = (ac)² + 9(bd)² + 3(ad+bc)²`.
///
/// Both sides are carried to the same five terms and matched. Nothing is
/// subtracted and nothing is divided, so it holds at zero coordinates as well; the
/// difference `ac - 3bd` enters later, through its square.
pub const BRAHMA_SCRIPT: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. ((((a * a) + (3 * (b * b))) * ((c * c) + (3 * (d * d)))) + (6 * ((a * b) * (c * d)))) = ((((a * c) * (a * c)) + (9 * ((b * d) * (b * d)))) + (3 * (((a * d) + (b * c)) * ((a * d) + (b * c)))))\nsteps:\n  intros\n  identity\n";


/// `(3*x)*(3*x) = 9*(x*x)`: two threes on one factor make a nine.
pub const PULL_NINE_AT_SCRIPT: &str =
    "script 1\ngoal: forall x. ((3 * x) * (3 * x)) = (9 * (x * x))\nsteps:\n  intros\n  identity\n";


/// `(b*d)*(a*c) = (a*b)*(c*d)`: the product of the two coordinates read one way is
/// the four coordinates read the other.
pub const BD_AC_SCRIPT: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. ((b * d) * (a * c)) = ((a * b) * (c * d))\nsteps:\n  intros\n  identity\n";


/// `6*(3*x) = 18*x`: six threes are eighteen.
pub const SIX_TIMES_THREE_SCRIPT: &str =
    "script 1\ngoal: forall x. (6 * (3 * x)) = (18 * x)\nsteps:\n  intros\n  identity\n";


/// `k*(3*x) = 3*(k*x)`: the coefficient comes out of the factor the distance
/// multiplies.
pub const K_TIMES_THREE_SCRIPT: &str =
    "script 1\ngoal: forall x. forall k. (k * (3 * x)) = (3 * (k * x))\nsteps:\n  intros\n  identity\n";


/// `9*x + 9*x = 18*x`: the two nines of a doubled term come back as eighteen.
pub const TWICE_NINE_SCRIPT: &str =
    "script 1\ngoal: forall x. ((9 * x) + (9 * x)) = (18 * x)\nsteps:\n  intros\n  identity\n";



/// `((3bd)² + k*(3bd)) + ((3bd)*k + k²) = k² + (9*(bd)² + 6*(bd)*k)`: the square of
/// `3*(b*d) + k`, opened and read as a value in `bd` and `k`.
///
/// This is `(ac)²` once the hypothesis says `3*(b*d) + k = a*c`, written without
/// the hypothesis so that it is a statement about the terms themselves.
pub const THREE_BD_SQUARE_SCRIPT: &str =
    "script 1\ngoal: forall k. forall b. forall d. ((((3 * (b * d)) * (3 * (b * d))) + (k * (3 * (b * d)))) + (((3 * (b * d)) * k) + (k * k))) = ((k * k) + ((9 * ((b * d) * (b * d))) + (6 * ((b * d) * k))))\nsteps:\n  intros\n  identity\n";




/// `2*x = x + x`: the numeral two is one plus one.
pub const TWO_AT_SCRIPT: &str =
    "script 1\ngoal: forall x. (2 * x) = (x + x)\nsteps:\n  intros\n  identity\n";



/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened:/// The right side of the Brahmagupta identity, opened: `(a*d + b*c)*(a*d + b*c)`
/// as a sum of three monomials.
pub const CROSS_SQUARE_SCRIPT: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. (((a * d) + (b * c)) * ((a * d) + (b * c))) = ((((a * d) * (a * d)) + ((b * c) * (a * d))) + (((a * d) * (b * c)) + ((b * c) * (b * c))))\nsteps:\n  intros\n  identity\n";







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
pub const REGROUP4_SCRIPT: &str =
    "script 1\ngoal: forall x. forall y. forall z. forall w. ((x + y) + (z + w)) = ((x + z) + (y + w))\nsteps:\n  intros\n  identity\n";





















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
pub const FOUR_SUM_FORM_SCRIPT: &str =
    "script 1\ngoal: forall p. forall q. (4 * (((p * p) + (p * q)) + (q * q))) = ((((2 * p) + q) * ((2 * p) + q)) + (3 * (q * q)))\nsteps:\n  intros\n  identity\n";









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
pub const FOUR_SUM_SQUARE_SCRIPT: &str =
    "script 1\ngoal: forall m. forall k. ((3 * (m * m)) + (((m + (2 * k)) * (m + (2 * k))) + (4 * (m * k)))) = (4 * ((m + k) * (m + k)))\nsteps:\n  intros\n  identity\n";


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
pub const SHARP_BOUND_ATTAINED_SCRIPT: &str =
    "script 1\ngoal: (3 * ((1 * 1) + (2 * 1))) = (3 * 3)\nsteps:\n  intros\n  identity\n";


/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the norm on the Eisenstein integers";


/// `6*((a*b)*(c*d)) = (a*c)*(3*(b*d)) + (3*(b*d))*(a*c)`.
///
/// The cross term of the Brahmagupta identity, written as the two products the
/// integer coordinates of `a*c - 3*b*d` actually form. Both sides are the same
/// six products; the point is the shape, because `(a*c)*(3*(b*d))` is the first
/// coordinate of `k*k` for `k = a*c - 3*b*d` read as a pair.
pub const SIX_IS_K_PRODUCTS_SCRIPT: &str =
    "script 1\ngoal: forall a. forall b. forall c. forall d. (6 * ((a * b) * (c * d))) = (((a * c) * (3 * (b * d))) + ((3 * (b * d)) * (a * c)))\nsteps:\n  intros\n  identity\n";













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
        ("four_norm", FOUR_NORM_SCRIPT),
        ("sum_square_at", SUM_SQUARE_AT_SCRIPT),
        ("three_at", THREE_AT_SCRIPT),
        ("double_square", DOUBLE_SQUARE_SCRIPT),
        ("double_mul", DOUBLE_MUL_SCRIPT),
        ("twice_three", TWICE_THREE_SCRIPT),
        ("cross_six", CROSS_SIX_SCRIPT),
        ("regroup", REGROUP_SCRIPT),
        ("pull_three", PULL_THREE_SCRIPT),
        ("pull_nine", PULL_NINE_SCRIPT),
        ("brahma_left_norm", BRAHMA_LEFT_NORM_SCRIPT),
        ("brahma_right_norm", BRAHMA_RIGHT_NORM_SCRIPT),
        ("brahma", BRAHMA_SCRIPT),
        ("pull_nine_at", PULL_NINE_AT_SCRIPT),
        ("bd_ac", BD_AC_SCRIPT),
        ("six_times_three", SIX_TIMES_THREE_SCRIPT),
        ("k_times_three", K_TIMES_THREE_SCRIPT),
        ("twice_nine", TWICE_NINE_SCRIPT),
        ("three_bd_square", THREE_BD_SQUARE_SCRIPT),
        ("two_at", TWO_AT_SCRIPT),
        ("cross_square", CROSS_SQUARE_SCRIPT),
        ("regroup4", REGROUP4_SCRIPT),
        ("four_sum_form", FOUR_SUM_FORM_SCRIPT),
        ("four_sum_square", FOUR_SUM_SQUARE_SCRIPT),
        ("sharp_bound_attained", SHARP_BOUND_ATTAINED_SCRIPT),
        ("six_is_k_products", SIX_IS_K_PRODUCTS_SCRIPT),
    ] {
        let theorem = crate::kernel::run_script(&env, script).map_err(Error::Refused)?;
        out.push((name, theorem));
    }
    Ok(out)
}


#[cfg(test)]
mod tests {
    /// The gap `self_double` bridges, and the bridge.
    ///
    /// The printer does not fold `x + x` into `2*x`: they are different terms and
    /// the kernel says so. `self_double` is the four-rule chain that carries one
    /// to the other, and this test records that the gap is real before it closes
    /// it.
    #[test]
    fn a_doubled_term_is_two_times_it() {
        let x = Term::var("x");
        let sum = x.clone() + x.clone();
        let twice = Term::lit(2) * x.clone();
        assert_ne!(
            crate::artifact::show_term(&sum),
            crate::artifact::show_term(&twice),
            "the tree folds `x + x` into `2*x`, so there is no gap for this to guard"
        );
        let t = self_double(&x).expect("x + x = 2*x");
        assert_eq!(t.concl(), &Prop::Eq(sum, twice), "the conclusion is the bridge");
        assert_eq!(t.hyps().len(), 0, "and it assumes nothing");
    }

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

    /// Does the order the three products are written in change what the match costs?
    ///
    /// `same_terms_flat` is `align`, which carries each term of one side to the
    /// front of the other one at a time, so its cost is the distance each term
    /// has to travel. The three products of the right side can be written in any
    /// order without changing what the theorem says - it is a sum - so all six
    /// orders are measured here and the table says which is cheapest.
    #[test]
    fn the_order_of_the_three_products_is_measured() {
        let v = |n: &str| Term::var(n);
        let (a1, a2, b1, b2) = (v("a1"), v("a2"), v("b1"), v("b2"));
        let (c1, c2, d1, d2) = (v("c1"), v("c2"), v("d1"), v("d2"));
        let (zero, one, two) = (Term::lit(0), Term::lit(1), Term::lit(2));
        let x = Coords::new(&a1, &a2, &b1, &b2);
        let y = Coords::new(&c1, &c2, &d1, &d2);
        let p = |u: &Term, w: &Term| u.clone() * w.clone();
        let ac = (p(&a1, &c1) + p(&a2, &c2), p(&a1, &c2) + p(&a2, &c1));
        let bd = (p(&b1, &d1) + p(&b2, &d2), p(&b1, &d2) + p(&b2, &d1));
        let ab = (a1.clone() + b1.clone(), a2.clone() + b2.clone());
        let cd = (c1.clone() + d1.clone(), c2.clone() + d2.clone());
        let abcd = (
            p(&ab.0, &cd.0) + p(&ab.1, &cd.1),
            p(&ab.0, &cd.1) + p(&ab.1, &cd.0),
        );
        let rational = |u: &(Term, Term)| Coords::new(&u.0, &u.1, &zero, &zero);
        let w1 = Coords::new(&one, &zero, &zero, &one);
        let w2 = Coords::new(&zero, &one, &zero, &two);
        let w3 = Coords::new(&zero, &zero, &one, &zero);
        let t = [
            mul_coordinates(&rational(&ac), &w1),
            mul_coordinates(&rational(&bd), &w2),
            mul_coordinates(&rational(&abcd), &w3),
        ];
        let lhs = mul_coordinates(&x, &y);
        let perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
        for pm in perms {
            let (i, j, k) = (pm[0], pm[1], pm[2]);
            let sum = Coords {
                r1: t[i].r1.clone() + t[j].r1.clone() + t[k].r1.clone(),
                r2: t[i].r2.clone() + t[j].r2.clone() + t[k].r2.clone(),
                i1: t[i].i1.clone() + t[j].i1.clone() + t[k].i1.clone(),
                i2: t[i].i2.clone() + t[j].i2.clone() + t[k].i2.clone(),
            };
            let mut out = Vec::new();
            for (tag, l1, l2, r1, r2) in [
                ("real", &lhs.r1, &lhs.r2, &sum.r1, &sum.r2),
                ("imag", &lhs.i1, &lhs.i2, &sum.i1, &sum.i2),
            ] {
                let (a, _pa) = opened(&(l1.clone() + r2.clone())).expect("open a");
                let (b, _pb) = opened(&(r1.clone() + l2.clone())).expect("open b");
                let same = same_terms_flat(&a, &b).expect("same");
                let back = same_terms_flat(&b, &a).expect("same reversed");
                out.push(format!(
                    "{tag}_same={}/{} {tag}_reversed={}/{}",
                    same.steps(), same.occurrences(), back.steps(), back.occurrences()
                ));
            }
            println!("ORDER {pm:?} {}", out.join(" "));
        }
    }

    /// The cost of `mul_is_three_products`, stage by stage: a measurement of a
    /// known theorem's shape, not a proof of anything.
    ///
    /// The theorem is rebuilt here one stage at a time - `expanded`,
    /// `literals_out`, `opened`, `same_terms_flat`, the chain, `z_intro`,
    /// `and_intro`, the eight `all_intro`s - and each stage prints its own
    /// `kernel_steps` and `occurrences`. `kernel_steps` is what the pin records
    /// and what `recorder::emit` writes and `artifact::check` recomputes;
    /// `occurrences` is the same derivation counted in occurrences, which is
    /// where a term that got big shows up. The rebuild is held to the theorem
    /// itself at the end: the two derivations have to have the same size, so the
    /// split below adds up to the recorded number and not to an estimate of it.
    ///
    /// What it settles: the 7,644 is four distributions plus one 20-leaf match.
    /// The imaginary half is 66% of it. The leaf count is doubled by `-1 - 2w`
    /// being read as `1 + 1`, which is what `literals_out` does to a numeral, and
    /// the two sides of the match are 8 leaves each on the real half against 20
    /// each on the imaginary one. In occurrences the weight is somewhere else
    /// again: the four `expanded` calls are 79.7% of the 90,050, while
    /// `same_terms_flat` is 12.1% of it. The two counters charge different stages,
    /// so a change has to say which one it is being measured against.
    ///
    /// Two cheaper routes were measured here and rejected, so that nobody spends
    /// another night on them:
    ///
    /// - The three products of the right side are a sum, so they can be written in
    ///   any order, and all six were measured. The cheapest, `t1 + t3 + t2`, takes
    ///   the imaginary match from 2,071 steps to 1,724 - 347 steps, 4.5% of the
    ///   theorem. Rejected: it changes the statement a reader checks the
    ///   mathematics against, and a reordering for a counter is the tree bending
    ///   to the instrument.
    /// - `t2::polynomial`, the normal form `square_shift_is_four_norms` uses, does
    ///   accept both sides here and both halves do come out on the same normal
    ///   form. It costs 1,248 + 1,248 on the real half, 296 steps better than
    ///   2,792, and 8,636 + 9,180 on the imaginary half - 3.5x worse than 5,045.
    ///   Rejected on the measurement.
    ///
    /// Neither route is the real lever. The real lever is the leaf count, and the
    /// leaf count is bought by the shear that makes one proof serve three regions:
    /// the same `(a + b)` that shares the proof is the one that doubles the leaves.
    #[test]
    fn the_cost_of_mul_is_three_products_is_measured_stage_by_stage() {
        fn m(name: &str, t: &Thm) {
            println!("MEASURE {name} kernel_steps={} occurrences={}", t.steps(), t.occurrences());
        }
        // One half of the identity: `opened` split into its two rules, then the match.
        let half = |tag: &str, left: &Term, right: &Term| -> Thm {
            let (le, pe) = expanded(left).expect("expanded left");
            m(&format!("{tag}/expanded_left"), &pe);
            let (l, pl) = literals_out(&le).expect("literals_out left");
            m(&format!("{tag}/literals_out_left"), &pl);
            let (re, qe) = expanded(right).expect("expanded right");
            m(&format!("{tag}/expanded_right"), &qe);
            let (r, ql) = literals_out(&re).expect("literals_out right");
            m(&format!("{tag}/literals_out_right"), &ql);
            println!("LEAVES {tag} left={} right={}", leaf_count(&l), leaf_count(&r));
            let pl = peano::chain(&[pe, pl]).expect("open left");
            m(&format!("{tag}/open_left"), &pl);
            let ql = peano::chain(&[qe, ql]).expect("open right");
            m(&format!("{tag}/open_right"), &ql);
            let same = same_terms_flat(&l, &r).expect("same_terms_flat");
            m(&format!("{tag}/same_terms_flat"), &same);
            let sr = sym(nat_env(), &ql).expect("sym");
            let eq = peano::chain(&[pl, same, sr]).expect("chain");
            m(&format!("{tag}/chain"), &eq);
            eq
        };
        let v = |n: &str| Term::var(n);
        let (a1, a2, b1, b2) = (v("a1"), v("a2"), v("b1"), v("b2"));
        let (c1, c2, d1, d2) = (v("c1"), v("c2"), v("d1"), v("d2"));
        let (zero, one, two) = (Term::lit(0), Term::lit(1), Term::lit(2));
        let x = Coords::new(&a1, &a2, &b1, &b2);
        let y = Coords::new(&c1, &c2, &d1, &d2);
        let p = |u: &Term, w: &Term| u.clone() * w.clone();
        let ac = (p(&a1, &c1) + p(&a2, &c2), p(&a1, &c2) + p(&a2, &c1));
        let bd = (p(&b1, &d1) + p(&b2, &d2), p(&b1, &d2) + p(&b2, &d1));
        let ab = (a1.clone() + b1.clone(), a2.clone() + b2.clone());
        let cd = (c1.clone() + d1.clone(), c2.clone() + d2.clone());
        let abcd = (
            p(&ab.0, &cd.0) + p(&ab.1, &cd.1),
            p(&ab.0, &cd.1) + p(&ab.1, &cd.0),
        );
        let rational = |u: &(Term, Term)| Coords::new(&u.0, &u.1, &zero, &zero);
        let w1 = Coords::new(&one, &zero, &zero, &one);
        let w2 = Coords::new(&zero, &one, &zero, &two);
        let w3 = Coords::new(&zero, &zero, &one, &zero);
        let t1 = mul_coordinates(&rational(&ac), &w1);
        let t2 = mul_coordinates(&rational(&bd), &w2);
        let t3 = mul_coordinates(&rational(&abcd), &w3);
        let sum = Coords {
            r1: t1.r1.clone() + t2.r1.clone() + t3.r1.clone(),
            r2: t1.r2.clone() + t2.r2.clone() + t3.r2.clone(),
            i1: t1.i1.clone() + t2.i1.clone() + t3.i1.clone(),
            i2: t1.i2.clone() + t2.i2.clone() + t3.i2.clone(),
        };
        let lhs = mul_coordinates(&x, &y);
        let real_eq = half("real", &(lhs.r1.clone() + sum.r2.clone()), &(sum.r1.clone() + lhs.r2.clone()));
        let real = z_intro(&lhs.r1, &lhs.r2, &sum.r1, &sum.r2, &real_eq).expect("z_intro real");
        m("real/integer_pair_equal", &real);
        let imag_eq = half("imag", &(lhs.i1.clone() + sum.i2.clone()), &(sum.i1.clone() + lhs.i2.clone()));
        let imag = z_intro(&lhs.i1, &lhs.i2, &sum.i1, &sum.i2, &imag_eq).expect("z_intro imag");
        m("imag/integer_pair_equal", &imag);
        let both = and_intro(nat_env(), &real, &imag).expect("and_intro");
        m("and_intro", &both);
        let mut t = both;
        for name in ["d2", "d1", "c2", "c1", "b2", "b1", "a2", "a1"] {
            t = all_intro(nat_env(), name, &t).expect("all_intro");
            m(&format!("all_intro/{name}"), &t);
        }
        m("TOTAL_rebuilt", &t);
        let whole = mul_is_three_products().expect("the law builds");
        m("mul_is_three_products", &whole);
        assert_eq!(
            whole.steps(),
            t.steps(),
            "the rebuilt derivation is the size of the theorem's own"
        );
        assert_eq!(whole.occurrences(), t.occurrences(), "and the same in occurrences");
    }

    /// The anisotropy, measured on its own: `x*x = 0 |- x = 0` and the norm's.
    #[test]
    fn the_norm_is_anisotropic_and_the_steps_are_these() {
        let sq = squares_zero(&Term::var("x")).expect("a square vanishes only at zero");
        assert!(sq.hyps().is_empty());
        println!("squares_zero kernel_steps={}", sq.steps());
        let nz = norm_nat_zero(
            &Term::var("a"), &Term::var("b"), &Term::var("k"), &Term::var("n"),
        )
        .expect("a zero norm forces the pair of zeros");
        assert!(nz.hyps().is_empty());
        println!("norm_nat_zero kernel_steps={}", nz.steps());
    }

    /// The three laws of this batch, measured on their own.
    #[test]
    fn the_hand_proved_laws_are_measured_on_their_own() {
        for (name, t) in [
            ("norm_nat_shape", norm_nat_shape()),
            ("mul_real_is_the_integer_difference", mul_real_is_the_integer_difference()),
            ("mul_imag_is_the_integer_sum", mul_imag_is_the_integer_sum()),
        ] {
            let t = t.expect("the law builds");
            assert!(t.hyps().is_empty(), "{name} carries a hypothesis");
            println!("{name} kernel_steps={}", t.steps());
        }
    }




    #[test]
    fn every_pair_of_naturals_has_a_distance_and_a_norm() {
        let t = norm_nat_total().expect("the relation is total");
        assert!(t.hyps().is_empty(), "totality carries no hypothesis");
        println!("norm_nat_total {}", crate::peano::show(t.concl()));
        println!("norm_nat_total kernel_steps={}", t.steps());
    }

    #[test]
    fn the_norm_does_not_depend_on_the_order_of_the_pair() {
        let t = norm_nat_swap().expect("the value is symmetric");
        assert!(t.hyps().is_empty(), "symmetry carries no hypothesis");
        println!("norm_nat_swap {}", crate::peano::show(t.concl()));
        println!("norm_nat_swap kernel_steps={}", t.steps());
    }

    #[test]
    fn the_distance_is_one_number() {
        let t = norm_nat_distance().expect("the distance is unique");
        assert!(t.hyps().is_empty(), "the distance carries no hypothesis");
        println!("norm_nat_distance {}", crate::peano::show(t.concl()));
        println!("norm_nat_distance kernel_steps={}", t.steps());
    }

    #[test]
    fn the_value_is_a_function_of_the_pair() {
        let t = norm_nat_unique().expect("the value is unique");
        assert!(t.hyps().is_empty(), "uniqueness carries no hypothesis");
        println!("norm_nat_unique {}", crate::peano::show(t.concl()));
        println!("norm_nat_unique kernel_steps={}", t.steps());
    }






    #[test]
    fn the_real_coordinate_of_a_product_is_associative() {
        let t = mul_real_is_associative().expect("the real axis builds");
        assert!(t.hyps().is_empty(), "the real axis carries no hypothesis");
        println!("mul_real_is_associative kernel_steps={}", t.steps());
        println!("mul_real_is_associative {}", crate::peano::show(t.concl()));
    }

    /// The `w` axis, which the doc comment here used to call unreachable.
    ///
    /// The search closes at depth 6 and budget 400, 341,138 occurrences against
    /// the real axis's 131,240. What stopped it before was the stack: on a thread
    /// with 512 MB it is the cheapest limit that works, so "killed for memory"
    /// was a frame overflow and not an exhausted search.
    #[test]
    fn the_product_is_associative_on_the_element() {
        let t = mul_is_associative().expect("the element law builds");
        assert!(t.hyps().is_empty(), "no hypothesis");
        println!("mul_is_associative kernel_steps={} occurrences={}", t.steps(), t.occurrences());
        println!("mul_is_associative {}", crate::peano::show(t.concl()));
    }

    #[test]
    fn the_w_coordinate_of_a_product_is_associative() {
        let t = mul_imag_is_associative().expect("the w axis builds");
        assert!(t.hyps().is_empty(), "the w axis carries no hypothesis");
        println!("mul_imag_is_associative kernel_steps={}", t.steps());
        println!("mul_imag_is_associative occurrences={}", t.occurrences());
    }





    #[test]
    fn the_region_distance_is_under_q_plus_k() {
        let t = distance_le_stated().expect("the distance is bounded");
        println!("distance_le_of_region {}", crate::peano::show(t.concl()));
        println!("distance_le_of_region kernel_steps={}", t.steps());
    }

    #[test]
    fn the_sharp_region_is_under_a_third() {
        let t = region_sharp_stated().expect("the sharp region is under a third");
        println!("region_sharp {}", crate::peano::show(t.concl()));
        println!("region_sharp kernel_steps={}", t.steps());
    }

    #[test]
    fn the_mixed_form_is_two_squares() {
        let t = four_sum_form(&Term::var("p"), &Term::var("q"))
            .expect("the mixed form opens");
        assert!(t.hyps().is_empty(), "the identity carries no hypothesis");
        println!("four_sum_form {}", crate::peano::show(t.concl()));
        println!("four_sum_form kernel_steps={}", t.steps());
    }

    #[test]
    fn the_mixed_region_is_under_a_third() {
        let t = region_mixed_stated().expect("the mixed region is under a third");
        println!("region_mixed {}", crate::peano::show(t.concl()));
        println!("region_mixed kernel_steps={}", t.steps());
    }

    #[test]
    fn the_same_sign_corner_needs_no_order_on_the_pair() {
        let t = region_same_stated().expect("the corner closes without an order");
        println!("region_same {}", crate::peano::show(t.concl()));
        println!("region_same kernel_steps={}", t.steps());
    }

    #[test]
    fn the_unsigned_point_is_a_natural_pair() {
        let (a1, a2, k) = (Term::var("a1"), Term::var("a2"), Term::var("k"));
        let (zero, n) = (Term::lit(0), Term::var("M"));
        let hn_hyp = norm_z(&a1, &zero, &a2, &zero, &n);
        let ha_hyp = apart(&a1, &a2, &k);
        let hn = assume(nat_env(), hn_hyp.clone()).expect("the norm");
        let ha = assume(nat_env(), ha_hyp.clone()).expect("the distance");
        let t = norm_z_to_norm_nat(&a1, &a2, &k, &hn, &ha).expect("the natural pair");
        let t = imp_intro(nat_env(), &ha_hyp, &t).expect("discharge the distance");
        let t = imp_intro(nat_env(), &hn_hyp, &t).expect("discharge the norm");
        let t = all_intro(nat_env(), "k", &t).expect("k");
        let t = all_intro(nat_env(), "a2", &t).expect("a2");
        let t = all_intro(nat_env(), "a1", &t).expect("a1");
        println!("norm_z_to_norm_nat {}", crate::peano::show(t.concl()));
        println!("norm_z_to_norm_nat kernel_steps={}", t.steps());
        {
            let v = |n: &str| Term::var(n);
            let (x, y, m) = (v("x"), v("y"), v("m"));
            let big = Term::Succ(Box::new(m.clone()));
            // The goal is one existential with three binders, and a leaf reaches it
            // from the inside out: its residue is concrete in the inner bodies and
            // only the outermost body is fully symbolic, so every leaf lands on the
            // same proposition and `or_elim` can merge them.
            let body = |r: &Term, qf: &Term| -> Prop {
                Prop::Eq(
                    x.clone() + v("qs") * big.clone(),
                    (y.clone() + qf.clone() * big.clone()) + r.clone(),
                )
            };
            let go = |r: &Term, qf: &Term, qs: &Term, eq: &Thm, bound: &Thm| -> Result<Thm, Error> {
                assert!(matches!(bound.concl(), Prop::Le(a, b, _) if a == r && b == &big));
                println!("leaf r={:?} qf={:?} qs={:?} steps={}", r, qf, qs, eq.steps());
                let e1 = exists_intro(nat_env(), &body(r, qf), "qs", qs, eq)?;
                let b2 = Prop::Exists("qs".to_string(), Box::new(body(r, &v("qf"))));
                let e2 = exists_intro(nat_env(), &b2, "qf", qf, &e1)?;
                let b3 = Prop::Exists(
                    "qf".to_string(),
                    Box::new(Prop::Exists(
                        "qs".to_string(),
                        Box::new(body(&v("r"), &v("qf"))),
                    )),
                );
                exists_intro(nat_env(), &b3, "r", r, &e2)
            };
            let t = residue_mod(&x, &y, &big, &m, "1", &go).expect("residue of x - y");
            assert!(t.hyps().is_empty());
            assert!(matches!(t.concl(), Prop::Exists(name, _) if name == "r"));
            let sharp = residue_numerator_sharp_third_stated().expect("residues, corner, norm and sharp bound");
            assert!(sharp.hyps().is_empty());
            println!("residue_numerator_sharp_third steps={} occurrences={} state={}: {}", sharp.steps(), sharp.occurrences(), sharp.derivation_state(), crate::peano::show(sharp.concl()));
            assert_eq!(sharp.derivation_state(), "emittable");
        }
    }


    #[test]
    fn conjugation_fixes_one_and_sends_omega_to_its_inverse() -> Result<(), Error> {
        let (zero, one) = (Term::lit(0), Term::lit(1));
        let unit = Coords::new(&one, &zero, &zero, &zero);
        let omega = Coords::new(&zero, &zero, &one, &zero);
        let omega_inv = Coords::new(&zero, &one, &zero, &one);
        assert!(same_coords(&conjugate_coords(&unit), &unit)?.hyps().is_empty());
        assert!(same_coords(&conjugate_coords(&omega), &omega_inv)?.hyps().is_empty());
        let (p, _, _) = conjugate_product(&omega, &omega)?;
        assert!(same_coords(&p, &unit)?.hyps().is_empty());
        Ok(())
    }

    #[test]
    fn conjugation_is_an_involution_on_signed_pairs() -> Result<(), Error> {
        let v = Term::var;
        let z = Coords::new(&v("a1"), &v("a2"), &v("b1"), &v("b2"));
        let twice = conjugate_coords(&conjugate_coords(&z));
        assert!(same_coords(&twice, &z)?.hyps().is_empty());
        Ok(())
    }

    #[test]
    fn an_element_times_its_conjugate_is_its_real_integer_norm() -> Result<(), Error> {
        let v = Term::var;
        let z = Coords::new(&v("a1"), &v("a2"), &v("b1"), &v("b2"));
        let (n, zero) = (v("n"), Term::lit(0));
        let (p, real, imag) = conjugate_product(&z, &z)?;
        assert!(real.hyps().is_empty() && imag.hyps().is_empty());
        let hyp = norm_z(&z.r1, &z.r2, &z.i1, &z.i2, &n);
        let Prop::Eq(Term::add(_, negative), positive) = &hyp else {
            return Err(Error::Shape("expected the norm's positive and negative halves"));
        };
        let at_norm = integer_pair_equal(&p.r1, &p.r2, positive, negative)?;
        let norm = z_intro(positive, negative, &n, &zero, &chain_of(&[
            peano::add_zero_at(positive)?,
            sym(nat_env(), &assume(nat_env(), hyp.clone())?)?,
        ])?)?;
        let real = crate::z::z_trans(&at_norm, &norm)?;
        let imag = integer_pair_equal(&p.i1, &p.i2, &zero, &zero)?;
        let product = and_intro(nat_env(), &real, &imag)?;
        assert_eq!(*product.concl(), Prop::And(
            Box::new(Prop::Eq(p.r1.clone() + zero.clone().clone(), n.clone() + p.r2.clone())),
            Box::new(Prop::Eq(p.i1.clone() + zero.clone(), zero.clone().clone() + p.i2.clone())),
        ));
        assert!(imp_intro(nat_env(), &hyp, &product)?.hyps().is_empty());
        Ok(())
    }

    #[test]
    fn the_sharp_step_cancels_the_denominator() {
        let (n, nr, nn, mm, p) = (
            Term::var("n"),
            Term::var("Nr"),
            Term::var("N"),
            Term::var("M"),
            Term::var("p"),
        );
        let three = Term::lit(3);
        let region_hyp = Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(three.clone() * n.clone() + Term::var("k"), nn.clone() * nn.clone())),
        );
        let bridge_hyp = Prop::Eq(
            (nn.clone() * nn.clone()) * nr.clone(),
            mm.clone() * n.clone(),
        );
        let pos_hyp = Prop::Eq(nn.clone(), Term::Succ(Box::new(p.clone())));
        let hr = assume(nat_env(), region_hyp.clone()).expect("region");
        let hb = assume(nat_env(), bridge_hyp.clone()).expect("bridge");
        let hp = assume(nat_env(), pos_hyp.clone()).expect("positive");
        let t = sharp_step(&n, &nr, &nn, &mm, &p, &hr, &hb, &hp).expect("the step");
        let t = imp_intro(nat_env(), &pos_hyp, &t).expect("pos");
        let t = imp_intro(nat_env(), &bridge_hyp, &t).expect("bridge");
        let t = imp_intro(nat_env(), &region_hyp, &t).expect("region");
        println!("sharp_step {}", crate::peano::show(t.concl()));
        println!("sharp_step kernel_steps={}", t.steps());
    }

    #[test]
    fn a_nonzero_natural_is_a_successor() {
        let n = Term::var("M");
        let zero = Term::lit(0);
        let hyp = crate::neg::not(&Prop::Eq(n.clone(), zero.clone()));
        let h = assume(nat_env(), hyp.clone()).expect("nonzero");
        let t = succ_of_ne_zero(&n, &h).expect("a successor");
        let t = imp_intro(nat_env(), &hyp, &t).expect("discharge");
        let t = all_intro(nat_env(), "M", &t).expect("M");
        println!("succ_of_ne_zero {}", crate::peano::show(t.concl()));
        println!("succ_of_ne_zero kernel_steps={}", t.steps());
    }

    #[test]
    fn every_natural_is_zero_or_a_successor() {
        let t = zero_or_succ().expect("the split");
        println!("zero_or_succ {}", crate::peano::show(t.concl()));
        println!("zero_or_succ kernel_steps={}", t.steps());
    }

    #[test]
    fn the_norm_does_not_move_under_the_other_units() {
        let (a1, b1, a2, b2) = (Term::var("a1"), Term::var("b1"), Term::var("a2"), Term::var("b2"));
        let n = Term::var("M");
        let hyp = norm_z(&a1, &b1, &a2, &b2, &n);
        let h = assume(nat_env(), hyp.clone()).expect("the norm");
        for (name, t) in [
            ("omega2", norm_z_unit_omega2(&a1, &b1, &a2, &b2, &h)),
            ("neg_omega", norm_z_unit_neg_omega(&a1, &b1, &a2, &b2, &h)),
            ("neg_omega2", norm_z_unit_neg_omega2(&a1, &b1, &a2, &b2, &h)),
        ] {
            let t = t.expect("the unit keeps the norm");
            let t = imp_intro(nat_env(), &hyp, &t).expect("discharge the norm");
            let t = all_intro(nat_env(), "b2", &t).expect("b2");
            let t = all_intro(nat_env(), "a2", &t).expect("a2");
            let t = all_intro(nat_env(), "b1", &t).expect("b1");
            let t = all_intro(nat_env(), "a1", &t).expect("a1");
            println!("norm_z_unit_{} {}", name, crate::peano::show(t.concl()));
            println!("norm_z_unit_{} kernel_steps={}", name, t.steps());
        }
    }

    #[test]
    fn the_norm_does_not_move_under_minus_one() {
        let (a1, b1, a2, b2) = (Term::var("a1"), Term::var("b1"), Term::var("a2"), Term::var("b2"));
        let n = Term::var("M");
        let hyp = norm_z(&a1, &b1, &a2, &b2, &n);
        let h = assume(nat_env(), hyp.clone()).expect("the norm");
        let t = norm_z_unit_neg(&a1, &b1, &a2, &b2, &h).expect("the sign keeps the norm");
        let t = imp_intro(nat_env(), &hyp, &t).expect("discharge the norm");
        let t = all_intro(nat_env(), "b2", &t).expect("b2");
        let t = all_intro(nat_env(), "a2", &t).expect("a2");
        let t = all_intro(nat_env(), "b1", &t).expect("b1");
        let t = all_intro(nat_env(), "a1", &t).expect("a1");
        println!("norm_z_unit_neg {}", crate::peano::show(t.concl()));
        println!("norm_z_unit_neg kernel_steps={}", t.steps());
    }

    #[test]
    fn the_norm_does_not_move_under_omega() {
        let (a1, b1, a2, b2) = (Term::var("a1"), Term::var("b1"), Term::var("a2"), Term::var("b2"));
        let n = Term::var("M");
        let hyp = norm_z(&a1, &b1, &a2, &b2, &n);
        let h = assume(nat_env(), hyp.clone()).expect("the norm");
        let t = norm_z_unit_omega(&a1, &b1, &a2, &b2, &h).expect("the rotation keeps the norm");
        let t = imp_intro(nat_env(), &hyp, &t).expect("discharge the norm");
        let t = all_intro(nat_env(), "b2", &t).expect("b2");
        let t = all_intro(nat_env(), "a2", &t).expect("a2");
        let t = all_intro(nat_env(), "b1", &t).expect("b1");
        let t = all_intro(nat_env(), "a1", &t).expect("a1");
        println!("norm_z_unit_omega {}", crate::peano::show(t.concl()));
        println!("norm_z_unit_omega kernel_steps={}", t.steps());
    }

    #[test]
    fn align_handles_two_five_term_sums() {
        let (a2, k) = (Term::var("a2"), Term::var("k"));
        let aa = a2.clone() * a2.clone();
        let ka = k.clone() * a2.clone();
        let kk = k.clone() * k.clone();
        let a = aa.clone() + (ka.clone() + (ka.clone() + (kk.clone() + aa.clone())));
        let b = kk.clone() + (aa.clone() + (ka.clone() + (aa.clone() + ka.clone())));
        let t = align(&a, &b).expect("the same terms in another order");
        println!("align_five {}", crate::peano::show(t.concl()));
        println!("align_five kernel_steps={}", t.steps());
    }

    #[test]
    fn every_point_has_a_corner() {
        let t = selection().expect("a corner is always available");
        assert!(t.hyps().is_empty(), "the cover carries no hypothesis");
        println!("selection {}", crate::peano::show(t.concl()));
        println!("selection kernel_steps={}", t.steps());
    }

    #[test]
    fn the_gap_in_the_sharp_constant_is_four_mk() {
        let t = four_sum_square(&Term::var("m"), &Term::var("k"))
            .expect("the gap identity closes");
        assert!(t.hyps().is_empty(), "the identity carries no hypothesis");
        println!("four_sum_square {}", crate::peano::show(t.concl()));
        println!("four_sum_square kernel_steps={}", t.steps());
    }

    #[test]
    fn the_sharp_constant_is_attained() {
        let t = sharp_bound_attained().expect("the deep hole is an equality");
        assert!(t.hyps().is_empty(), "sharpness carries no hypothesis");
        println!("sharp_bound_attained {}", crate::peano::show(t.concl()));
        println!("sharp_bound_attained kernel_steps={}", t.steps());
    }

    #[test]
    fn a_zero_element_has_zero_norm() {
        let t = norm_is_zero_at_zero().expect("the zero direction builds");
        assert!(t.hyps().is_empty(), "the zero direction carries no hypothesis");
        println!("norm_is_zero_at_zero {}", crate::peano::show(t.concl()));
        println!("norm_is_zero_at_zero kernel_steps={}", t.steps());
    }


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

    #[test]
    fn coordinate_division_measured() {
        let v = |n: &str| Term::var(n);
        match super::coordinate_division_script(
            &v("a1"), &v("a2"), &v("b1"), &v("b2"),
            &v("c1"), &v("c2"), &v("d1"), &v("d2"), &v("m"),
        ) {
            Ok(t) => {
                println!("Q steps={} occ={}", t.steps(), t.occurrences());
                println!("Q {}", crate::peano::show(t.concl()));
                assert_eq!(
                    t.derivation_state(),
                    "emittable",
                    "the derivation has a hole, so the step count is not a step count"
                );
            }
            Err(e) => println!("Q err {e:?}"),
        }
    }

    fn fnv(bytes: &[u8]) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        for b in bytes {
            h ^= *b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    }

    /// The script and the hand-written proof, compared as derivations and not as
    /// totals: same state, same counters, and the same artifact text.
    #[test]
    fn the_script_is_the_hand_written_derivation() {
        let v = |n: &str| Term::var(n);
        let hand = super::coordinate_division_hand(
            &v("a1"), &v("a2"), &v("b1"), &v("b2"), &v("c1"), &v("c2"), &v("d1"), &v("d2"), &v("m"),
        )
        .expect("the hand-written proof builds");
        let script = super::coordinate_division_script(
            &v("a1"), &v("a2"), &v("b1"), &v("b2"), &v("c1"), &v("c2"), &v("d1"), &v("d2"), &v("m"),
        )
        .expect("the script builds");
        println!("HAND state={} steps={} occ={}", hand.derivation_state(), hand.steps(), hand.occurrences());
        println!("SCRIPT state={} steps={} occ={}", script.derivation_state(), script.steps(), script.occurrences());
        assert_eq!(hand.concl(), script.concl(), "the two prove the same statement");
        let a = crate::recorder::emit(&hand).expect("the hand-written derivation emits");
        let b = crate::recorder::emit(&script).expect("the script emits");
        println!("HAND bytes={} fnv={:016x}", a.len(), fnv(a.as_bytes()));
        println!("SCRIPT bytes={} fnv={:016x}", b.len(), fnv(b.as_bytes()));
        // Same statement, same counters, and the same artifact text: the script
        // is the derivation, not a proof that happens to cost the same.
        assert_eq!(hand.steps(), script.steps(), "the script costs what the proof costs");
        assert_eq!(hand.occurrences(), script.occurrences());
        assert_eq!(a, b, "the script is not the same derivation");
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

    #[test]
    fn the_two_pieces_alone() -> Result<(), Error> {
        let v = Term::var;
        let t = norm_value_le_the_larger(&v("sA"), &v("sB"), &v("k"))?;
        println!(
            "LE_LARGER state={} steps={} occ={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences()
        );
        let d = norm_value_at_the_distance(&v("a"), &v("b"), &v("k"))?;
        println!(
            "AT_DIST state={} steps={} occ={}",
            d.derivation_state(),
            d.steps(),
            d.occurrences()
        );
        Ok(())
    }

    #[test]
    fn the_bound_the_three_quarters_route_needs() -> Result<(), Error> {
        let v = Term::var;
        let (sa, sb, k, vv, n) = (v("sA"), v("sB"), v("k"), v("v"), v("N"));
        let (two, three, four) = (Term::lit(2), Term::lit(3), Term::lit(4));
        let sa2 = sa.clone() * sa.clone();
        let nn = n.clone() * n.clone();
        let two_sa = two.clone() * sa.clone();
        let h_pos = assume(nat_env(), Prop::Eq(two_sa.clone() + vv.clone(), n.clone()))?;
        let h_apart = assume(nat_env(), Prop::Eq(sb.clone() + k.clone(), sa.clone()))?;
        let le_n = imp_elim(nat_env(), &norm_value_le_the_larger(&sa, &sb, &k)?, &h_apart)?;
        let le_2sa = le_intro(nat_env(), &two_sa, &n, &vv, &h_pos)?;
        let scaled = order::mul_le_left(&le_n, &four)?;
        let same = crate::t2::identity(
            &(four.clone() * sa2.clone()),
            &(two_sa.clone() * two_sa.clone()),
        )?;
        let at_square = order::le_congr_right(&scaled, &same)?;
        let squared = square_monotone(&le_2sa)?;
        let step1 = order::le_trans(&at_square, &squared)?;
        let grown = divmod::le_add_right(&nn, &(two.clone() * nn.clone()))?;
        let three_nn = crate::t2::identity(
            &(nn.clone() + two.clone() * nn.clone()),
            &(three.clone() * nn.clone()),
        )?;
        let step2 = order::le_congr_right(&grown, &three_nn)?;
        let both = order::le_trans(&step1, &step2)?;
        println!(
            "QUARTER state={} steps={} occ={} hyps={}",
            both.derivation_state(),
            both.steps(),
            both.occurrences(),
            both.hyps().len()
        );
        println!("QUARTER concl {}", crate::peano::show(both.concl()));
        Ok(())
    }
}

#[cfg(test)]
mod measure_sign {
    use super::*;

    #[test]
    fn the_dominance() -> Result<(), Error> {
        let t = form_le_additive()?;
        println!(
            "FORM_LE_ADD state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        println!("FORM_LE_ADD concl {}", crate::peano::show(t.concl()));
        Ok(())
    }
}

#[cfg(test)]
mod measure_three_quarters {
    use super::*;

    #[test]
    fn the_additive_quarter_bound() -> Result<(), Error> {
        let v = Term::var;
        let (n, a, b, va, vb) = (v("N"), v("a"), v("b"), v("va"), v("vb"));
        let two = Term::lit(2);
        let h1 = assume(nat_env(), Prop::Eq(two.clone() * a.clone() + va.clone(), n.clone()))?;
        let h2 = assume(nat_env(), Prop::Eq(two.clone() * b.clone() + vb.clone(), n.clone()))?;
        let t = four_form_le_three_quarters(&n, &a, &b, &va, &vb, &h1, &h2)?;
        println!(
            "THREE_QUARTERS state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        println!("THREE_QUARTERS concl {}", crate::peano::show(t.concl()));
        Ok(())
    }
}

#[cfg(test)]
mod the_sign_is_what_the_bound_needs {
    use super::*;

    /// The two claims the bound stands on, pinned by shape and not by reasoning.
    ///
    /// 1. The distance bridge hands back a *branch*, not a magnitude: `a = b + c`
    ///    is `a - b = +c` and `b = a + c` is `a - b = -c`. That is what removes the
    ///    subtraction from the argument, so if a later change turned it into an
    ///    inequality on the magnitude alone, the proof would fall over silently.
    /// 2. On the same-sign branch the norm is exactly the form `form_le_additive`
    ///    bounds; on the mixed branch it is exactly the additive form, which needs
    ///    no inequality at all.
    #[test]
    fn the_branch_is_a_sign_and_the_forms_are_the_two_cases() -> Result<(), Error> {
        let v = Term::var;
        let zero = Term::lit(0);
        let (a, b, c) = (v("a"), v("b"), v("c"));
        let plus = crate::subtract::sub(&a, &b, &c);
        let minus = crate::subtract::sub(&b, &a, &c);
        assert_eq!(plus, Prop::Eq(a.clone(), b.clone() + c.clone()));
        assert_eq!(minus, Prop::Eq(b.clone(), a.clone() + c.clone()));
        println!("BRANCH_PLUS {plus:?}");
        println!("BRANCH_MINUS {minus:?}");
        let (d1, d2) = (v("d1"), v("d2"));
        let form = (d1.clone() * d1.clone() + d2.clone() * d2.clone()) + zero.clone();
        let bound = all_elim(nat_env(), &all_elim(nat_env(), &form_le_additive()?, &d1)?, &d2)?;
        match order::le_parts(bound.concl()) {
            Some((left, _)) => assert_eq!(*left, form, "the same-sign form is not the one bounded"),
            None => panic!("form_le_additive is not an inequality"),
        }
        println!("SAME_SIGN_FORM {form:?}");
        let additive = (d1.clone() * d1.clone() + d1.clone() * d2.clone()) + d2.clone() * d2.clone();
        let same = crate::kernel::refl(&additive)?;
        match same.concl() {
            Prop::Eq(l, r) => assert_eq!(l, r),
            _ => panic!("refl is not an equation"),
        }
        println!("MIXED_SIGN_FORM {additive:?}");
        Ok(())
    }
}

#[cfg(test)]
mod measure_norm_mul_at_elements {
    use super::*;

    #[test]
    fn the_general_multiplicativity() -> Result<(), Error> {
        // The proof is wide and the kernel walks it recursively; libtest gives a test
        // 8 MiB and that overflows. The proof is unchanged - only the stack it runs on.
        let handle = std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(|| -> Result<(), Error> {
            let v = Term::var;
            let x = Coords::new(&v("a1"), &v("a2"), &v("b1"), &v("b2"));
            let y = Coords::new(&v("c1"), &v("c2"), &v("d1"), &v("d2"));
            let t = norm_mul_at_elements(&x, &y)?;
            println!(
                "NMUL_AT state={} steps={} occ={} hyps={}",
                t.derivation_state(),
                t.steps(),
                t.occurrences(),
                t.hyps().len()
            );
            let mut closed = t;
            for name in ["d2", "d1", "c2", "c1", "b2", "b1", "a2", "a1"] {
                closed = all_intro(nat_env(), name, &closed)?;
            }
            println!(
                "NMUL_CLOSED state={} steps={} occ={}",
                closed.derivation_state(),
                closed.steps(),
                closed.occurrences()
            );
            Ok(())
    
            })
            .expect("the measurement thread starts");
        handle.join().expect("the measurement runs").expect("the proof builds");
        Ok(())
    }
}

#[cfg(test)]
mod measure_norm_of_the_conjugate {
    use super::*;

    #[test]
    fn the_mirror_keeps_the_norm() -> Result<(), Error> {
        let v = Term::var;
        let x = Coords::new(&v("a1"), &v("a2"), &v("b1"), &v("b2"));
        let t = norm_of_the_conjugate(&x)?;
        println!(
            "NCONJ state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        Ok(())
    }
}

#[cfg(test)]
mod measure_norm_respects_the_coordinates {
    use super::*;

    #[test]
    fn the_norm_sees_equal_coordinates() -> Result<(), Error> {
        let v = Term::var;
        let real = assume(nat_env(), Prop::Eq(v("a1").clone() + v("e2").clone(), v("e1").clone() + v("a2").clone()))?;
        let imag = assume(nat_env(), Prop::Eq(v("b1").clone() + v("f2").clone(), v("f1").clone() + v("b2").clone()))?;
        let t = norm_respects_the_coordinates(&real, &imag)?;
        println!(
            "NRC state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        Ok(())
    }
}

#[cfg(test)]
mod measure_remainder_times_the_mirror {
    use super::*;

    #[test]
    fn the_remainder_as_a_point() -> Result<(), Error> {
        let v = Term::var;
        let alpha = Coords::new(&v("a1"), &v("a2"), &v("b1"), &v("b2"));
        let beta = Coords::new(&v("c1"), &v("c2"), &v("d1"), &v("d2"));
        let q = Coords::new(&v("q1"), &v("q2"), &v("q3"), &v("q4"));
        let t = remainder_times_the_mirror(&alpha, &beta, &q)?;
        println!(
            "RTM state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        Ok(())
    }
}

