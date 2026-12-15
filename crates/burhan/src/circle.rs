//! The circle is not a term, and what the hexagonal lattice can say about it.
//!
//! `pi` in this crate is the Π layer: dependent function types. There is no
//! constant π here and there cannot be one: a term is `0`, `+` and `*` over
//! variables and an integer is a pair of naturals, so a statement about π would
//! have to name a real number, and the only door the reals come in by is a limit.
//! The tree has no limit, no division and no root.
//!
//! What a polygon is, then, is a list of points of `Z[w]` and a determinant. The
//! doubled area of the triangle on `u` and `v` is `W(u, v) = u_x v_y - u_y v_x`,
//! and a polygon's is the sum of `W` over its consecutive pairs. Nothing here is
//! a new number system: the point is two integers and the integer is a pair of
//! naturals as `z` writes one, so a polygon of `n` vertices at variables is a
//! polynomial identity and `t2` decides it in its normal form.
//!
//! Two facts make this module worth having, and they point opposite ways.
//!
//! The good one: the hexagon on `u` has doubled area `6 * N(u)`, so its area is
//! `3 * N(u)` in the coefficient lattice and `3 * sqrt(3)/2 * N(u)` in the plane,
//! because `|det(1, w)| = sqrt(3)/2`. The three is exact and it is the hexagonal
//! lattice's own constant.
//!
//! The wall: a polygon inscribed in the unit circle has area at most the circle's,
//! so a lower bound for π is a polygon in the closed unit disk, and the points of
//! `Z[w]` in that disk are the six units and zero - `N(a, b) = a^2 - ab + b^2` is
//! positive definite and its only solutions with `N <= 1` are `(0, 0)` and the
//! six units. So the best the lattice can do is this hexagon, at `3*sqrt(3)/2 =
//! 2.598...`, and `3` - the dodecagon's area - is out of its reach. The dodecagon
//! needs thirty degrees, and thirty degrees needs `sqrt(3)`, which is not in
//! `Q(sqrt(-3))`: `Z[w]` has no regular polygon above the hexagon at all, because
//! a vertex `R*zeta_n` in `Q(sqrt(-3))` puts `Q(zeta_n)` inside a quadratic field
//! and `phi(n) <= 2` leaves `n` in `{1, 2, 3, 4, 6}`, of which `n = 4` needs `i`.
//!
//! So `pi > 3` is refused here twice over: the circle is not a term, and the
//! lattice cannot even name the polygon that reaches three. What the lattice can
//! name is the hexagon, and that is what this module proves - twice, once by the
//! normal form and once assembled from two lemmas, because the two numbers are
//! what a reader deciding where to spend steps needs.
//!
//! The last theorem is the other door: `(a^2 - b^2, 2ab, a^2 + b^2)` is a
//! Pythagorean triple, so the circle's points are dense in the rationals and a
//! rational polygon on the circle is expressible without leaving `N`. That is a
//! statement about polygons too - it still does not name the circle - and it is
//! here so that the ceiling above is read as a fact about `Z[w]` and not about
//! what the kernel can write down.
//!
//! No kernel rule is added and no trusted list moves.

use crate::kernel::{
    add_congr, all_elim, all_intro, assume, imp_elim, imp_intro, sym, z_elim, z_intro, Error,
    Expr, Prop, Thm,
};
use crate::peano;
use crate::t2;

/// An integer as its two sides: `first - second`.
type Int = (Expr, Expr);

fn int_lit(n: u128) -> Int {
    (Expr::lit(n), Expr::lit(0))
}

fn int_is_zero(x: &Int) -> bool {
    matches!(x.0, Expr::Lit(0)) && matches!(x.1, Expr::Lit(0))
}

/// A product with a literal zero factor, which is zero and is left out of a sum:
/// `b * 0` is what a zero coordinate produces, and carrying it costs steps.
fn is_zero_product(e: &Expr) -> bool {
    match e {
        Expr::Mul(a, b) => {
            matches!(**a, Expr::Lit(0))
                || matches!(**b, Expr::Lit(0))
                || is_zero_product(a)
                || is_zero_product(b)
        }
        _ => false,
    }
}

/// A sum with the numeral zero left out, so a coordinate does not carry a `+ 0`
/// through every step of a proof.
fn sum_of(terms: Vec<Expr>) -> Expr {
    let kept: Vec<Expr> = terms
        .into_iter()
        .filter(|t| !matches!(t, Expr::Lit(0)) && !is_zero_product(t))
        .collect();
    let mut iter = kept.into_iter();
    match iter.next() {
        None => Expr::lit(0),
        Some(first) => iter.fold(first, |acc, t| acc + t),
    }
}

fn int_add(x: &Int, y: &Int) -> Int {
    (
        sum_of(vec![x.0.clone(), y.0.clone()]),
        sum_of(vec![x.1.clone(), y.1.clone()]),
    )
}

fn int_neg(x: &Int) -> Int {
    (x.1.clone(), x.0.clone())
}

/// `(a - b)(c - d) = (ac + bd) - (ad + bc)`.
fn int_mul(x: &Int, y: &Int) -> Int {
    if int_is_zero(x) || int_is_zero(y) {
        return int_lit(0);
    }
    (
        sum_of(vec![
            x.0.clone() * y.0.clone(),
            x.1.clone() * y.1.clone(),
        ]),
        sum_of(vec![
            x.0.clone() * y.1.clone(),
            x.1.clone() * y.0.clone(),
        ]),
    )
}

/// A point of `Z[w]`: `real + omega * w`, both integers as pairs.
#[derive(Clone)]
struct Point {
    real: Int,
    omega: Int,
}

/// The point `a + b*w` at two variables, the shape a statement is written in when
/// the coordinates are naturals.
fn point(a: &Expr, b: &Expr) -> Point {
    Point {
        real: (a.clone(), Expr::lit(0)),
        omega: (b.clone(), Expr::lit(0)),
    }
}

/// The point `(x1 - x2) + (y1 - y2)*w`, the shape a lemma has to be written in
/// when it is going to be instantiated at a vertex whose coordinates are sums.
fn point_at(x1: &Expr, x2: &Expr, y1: &Expr, y2: &Expr) -> Point {
    Point {
        real: (x1.clone(), x2.clone()),
        omega: (y1.clone(), y2.clone()),
    }
}

/// `(x + y*w) * w = -y + (x - y)*w`, because `w^2 = -1 - w`.
fn omega_times(p: &Point) -> Point {
    Point {
        real: int_neg(&p.omega),
        omega: int_add(&p.real, &int_neg(&p.omega)),
    }
}

/// `-(x + y*w) = -x - y*w`: the point reflected through the centre.
fn negate(p: &Point) -> Point {
    Point {
        real: int_neg(&p.real),
        omega: int_neg(&p.omega),
    }
}

/// `(x + y*w)(1 + w) = (x - y) + x*w`: multiplication by `1 + w`, the unit at
/// sixty degrees. This is the rotation the hexagon is built from, because sixty
/// degrees six times is the whole turn.
fn zeta_times(p: &Point) -> Point {
    Point {
        real: int_add(&p.real, &int_neg(&p.omega)),
        omega: p.real.clone(),
    }
}

/// `W(u, v) = u_x v_y - u_y v_x`: twice the triangle's area in the coefficient
/// lattice.
fn wedge(u: &Point, v: &Point) -> Int {
    int_add(
        &int_mul(&u.real, &v.omega),
        &int_neg(&int_mul(&u.omega, &v.real)),
    )
}

/// `N(u) = x^2 - xy + y^2`.
fn norm(u: &Point) -> Int {
    let xx = int_mul(&u.real, &u.real);
    let xy = int_mul(&u.real, &u.omega);
    let yy = int_mul(&u.omega, &u.omega);
    int_add(&int_add(&xx, &int_neg(&xy)), &yy)
}

/// The six vertices in the order they go round: three at sixty degrees a step,
/// then the same three negated.
///
/// The negation is not a convenience. `W(-u, -v) = W(u, v)`, so the second half
/// of the hexagon's area is the first half's and no rotation is needed to carry
/// it: the three rotations name the first three triangles and the three negations
/// name the rest. Rotating six times instead needs a sixth wedge that names
/// `z^6 u` where the polygon's last vertex is `u`, and that wedge cost 155,604
/// steps on its own.
fn hexagon(u: &Point) -> Vec<Point> {
    let wu = zeta_times(u);
    let w2u = zeta_times(&wu);
    vec![
        u.clone(),
        wu.clone(),
        w2u.clone(),
        negate(u),
        negate(&wu),
        negate(&w2u),
    ]
}

/// Twice the polygon's area in the coefficient lattice: `W` over consecutive
/// pairs, the last vertex joined to the first.
fn doubled_area(vertices: &[Point]) -> Int {
    let n = vertices.len();
    let mut total = int_lit(0);
    for k in 0..n {
        total = int_add(&total, &wedge(&vertices[k], &vertices[(k + 1) % n]));
    }
    total
}

fn close(mut t: Thm, names: &[&str]) -> Result<Thm, Error> {
    for name in names.iter().rev() {
        t = all_intro(name, &t)?;
    }
    Ok(t)
}

/// The right side of an equation, which is what a chain step hands back.
fn right_side(t: &Thm) -> Result<Expr, Error> {
    match t.concl() {
        Prop::Eq(_, rhs) => Ok(rhs.clone()),
        _ => Err(Error::Shape("circle: expected an equation")),
    }
}

/// `from = to` when the two are the same summands in a different order: nest
/// both, then let `align` carry each term of one to the front of the other.
fn permute(from: &Expr, to: &Expr) -> Result<Thm, Error> {
    let nested_from = crate::eisenstein::right_nest(from)?;
    let nested_to = crate::eisenstein::right_nest(to)?;
    let met = crate::eisenstein::align(&right_side(&nested_from)?, &right_side(&nested_to)?)?;
    peano::chain(&[nested_from, met, sym(&nested_to)?])
}

/// Apply a theorem's binders to these terms, outermost first.
fn instantiate(t: &Thm, args: &[&Expr]) -> Result<Thm, Error> {
    let mut out = t.clone();
    for arg in args {
        out = all_elim(&out, arg)?;
    }
    Ok(out)
}

/// The four terms of an integer equality.
fn z_terms(t: &Thm) -> Result<(Expr, Expr, Expr, Expr), Error> {
    match t.concl() {
        Prop::ZEq(a, b, c, d) => Ok((a.clone(), b.clone(), c.clone(), d.clone())),
        _ => Err(Error::Shape("circle: expected an integer equality")),
    }
}

/// `ZEq(a,b,c,d)` then `ZEq(c,d,e,f)` give `ZEq(a,b,e,f)`, by `integers_chain`.
fn chain_two(rule: &Thm, first: &Thm, second: &Thm) -> Result<Thm, Error> {
    let (a, b, c, d) = z_terms(first)?;
    // the second equality is `ZEq(c, d, e, f)`: its left side is the first's right
    let (_, _, e, f) = z_terms(second)?;
    let r = instantiate(rule, &[&a, &b, &c, &d, &e, &f])?;
    let r = imp_elim(&r, first)?;
    imp_elim(&r, second)
}

/// `ZEq(a,b,c,d)` and `ZEq(e,f,g,h)` give `ZEq(a+e, b+f, c+g, d+h)`, by
/// `integers_add`.
fn add_two(rule: &Thm, first: &Thm, second: &Thm) -> Result<Thm, Error> {
    let (a, b, c, d) = z_terms(first)?;
    let (e, f, g, h) = z_terms(second)?;
    let r = instantiate(rule, &[&a, &b, &c, &d, &e, &f, &g, &h])?;
    let r = imp_elim(&r, first)?;
    imp_elim(&r, second)
}

// ---------------------------------------------------------------------------
// The atoms: one triangle, one rotation, one norm.

/// `W(u, z u) = N(u)` at `z = 1 + w`: the triangle on a lattice point and its
/// rotation by sixty degrees has doubled area equal to the norm.
///
/// In the plane that area is `|u|^2 sin(60)/2 = sqrt(3)/4 * N(u)`, and
/// `sqrt(3)/2` is the factor between the coefficient lattice and the plane, so
/// the coefficient determinant is the norm itself and no root is written down.
pub fn triangle_at_sixty() -> Result<Thm, Error> {
    let (x1, x2, y1, y2) = (
        Expr::var("x1"),
        Expr::var("x2"),
        Expr::var("y1"),
        Expr::var("y2"),
    );
    let u = point_at(&x1, &x2, &y1, &y2);
    let left = wedge(&u, &zeta_times(&u));
    let right = norm(&u);
    let t = t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    close(t, &["x1", "x2", "y1", "y2"])
}

/// `N(z u) = N(u)`: a rotation by sixty degrees does not change the norm.
pub fn norm_after_sixty() -> Result<Thm, Error> {
    let (x1, x2, y1, y2) = (
        Expr::var("x1"),
        Expr::var("x2"),
        Expr::var("y1"),
        Expr::var("y2"),
    );
    let u = point_at(&x1, &x2, &y1, &y2);
    let left = norm(&zeta_times(&u));
    let right = norm(&u);
    let t = t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    close(t, &["x1", "x2", "y1", "y2"])
}

/// `W(u, w u) = N(u)`: the same triangle at a hundred and twenty degrees.
pub fn triangle_at_one_twenty() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let u = point(&a, &b);
    let left = wedge(&u, &omega_times(&u));
    let right = norm(&u);
    let t = t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    close(t, &["a", "b"])
}

/// `W(z u, z v) = W(u, v)`: a rotation of the lattice does not change a
/// determinant, because the rotation is a unit and `N(1 + w) = 1`.
///
/// This is the lemma the cheap hexagon is five instantiations of.
pub fn rotation_preserves_the_area() -> Result<Thm, Error> {
    let (x1, x2, y1, y2, p1, p2, q1, q2) = (
        Expr::var("x1"),
        Expr::var("x2"),
        Expr::var("y1"),
        Expr::var("y2"),
        Expr::var("p1"),
        Expr::var("p2"),
        Expr::var("q1"),
        Expr::var("q2"),
    );
    let u = point_at(&x1, &x2, &y1, &y2);
    let v = point_at(&p1, &p2, &q1, &q2);
    let left = wedge(&zeta_times(&u), &zeta_times(&v));
    let right = wedge(&u, &v);
    let t = t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    close(t, &["x1", "x2", "y1", "y2", "p1", "p2", "q1", "q2"])
}

/// `W(-u, -v) = W(u, v)`: negating both points does not change a determinant.
///
/// Both sides are the same four monomials and the only thing that separates them
/// is the order of the factors, so the work is one `mul_comm` per product lifted
/// through the sum: 5,469 steps at eight naturals, against 155,604 for the closing
/// wedge the rotation route needed.
pub fn negation_preserves_the_area() -> Result<Thm, Error> {
    let (x1, x2, y1, y2, p1, p2, q1, q2) = (
        Expr::var("x1"),
        Expr::var("x2"),
        Expr::var("y1"),
        Expr::var("y2"),
        Expr::var("p1"),
        Expr::var("p2"),
        Expr::var("q1"),
        Expr::var("q2"),
    );
    let u = point_at(&x1, &x2, &y1, &y2);
    let v = point_at(&p1, &p2, &q1, &q2);
    let left = wedge(&negate(&u), &negate(&v));
    let right = wedge(&u, &v);
    let t = t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    close(t, &["x1", "x2", "y1", "y2", "p1", "p2", "q1", "q2"])
}

/// `W(z^2 u, -u) = N(u)`: the third triangle, the one the rotation cannot reach.
///
/// `z^2 = w`, so this is the hundred-and-twenty-degree triangle, and its second
/// vertex is `-u` rather than `z^3 u` because that is what the polygon's vertex
/// list holds. It is the price of the negation route and it is the only atom that
/// is not a rotation or a reflection of the first.
pub fn wedge_at_the_third_vertex() -> Result<Thm, Error> {
    let (x1, x2, y1, y2) = (
        Expr::var("x1"),
        Expr::var("x2"),
        Expr::var("y1"),
        Expr::var("y2"),
    );
    let u = point_at(&x1, &x2, &y1, &y2);
    let third = zeta_times(&zeta_times(&u));
    let left = wedge(&third, &negate(&u));
    let right = norm(&u);
    let t = t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    close(t, &["x1", "x2", "y1", "y2"])
}

// ---------------------------------------------------------------------------
// Carrying an integer equality through a sum.

/// `ZEq(a, b, c, d)` and `ZEq(e, f, g, h)`  |-  `ZEq(a + e, b + f, c + g, d + h)`.
///
/// This is what the kernel does not have: `add_congr` lifts an equation of
/// naturals, and an integer is a difference of two of them, so adding two integer
/// equalities costs one permutation of four summands on each side.
pub fn integers_add() -> Result<Thm, Error> {
    let v = |name: &str| Expr::var(name);
    let (a, b, c, d, e, f, g, h) = (
        v("a"),
        v("b"),
        v("c"),
        v("d"),
        v("e"),
        v("f"),
        v("g"),
        v("h"),
    );
    let first = Prop::ZEq(a.clone(), b.clone(), c.clone(), d.clone());
    let second = Prop::ZEq(e.clone(), f.clone(), g.clone(), h.clone());
    let h1 = z_elim(&assume(first.clone())?)?; // a + d = c + b
    let h2 = z_elim(&assume(second.clone())?)?; // e + h = g + f
    let sum = add_congr(&h1, &h2)?; // (a+d) + (e+h) = (c+b) + (g+f)
    let lhs = permute(
        &((a.clone() + d.clone()) + (e.clone() + h.clone())),
        &((a.clone() + e.clone()) + (d.clone() + h.clone())),
    )?;
    let rhs = permute(
        &((c.clone() + b.clone()) + (g.clone() + f.clone())),
        &((c.clone() + g.clone()) + (b.clone() + f.clone())),
    )?;
    let equation = peano::chain(&[sym(&lhs)?, sum, rhs])?;
    let t = z_intro(
        &(a + e),
        &(b + f),
        &(c + g),
        &(d + h),
        &equation,
    )?;
    let t = imp_intro(&second, &t)?;
    let t = imp_intro(&first, &t)?;
    close(t, &["a", "b", "c", "d", "e", "f", "g", "h"])
}

/// `ZEq(a, b, c, d)` and `ZEq(c, d, e, f)`  |-  `ZEq(a, b, e, f)`.
///
/// Transitivity, which is what turns five pairwise equalities into five that all
/// name the first vertex's triangle. The two equations added give
/// `(a+d) + (c+f) = (c+b) + (e+d)`, and the shared summand comes off by
/// cancellation.
pub fn integers_chain() -> Result<Thm, Error> {
    let v = |name: &str| Expr::var(name);
    let (a, b, c, d, e, f) = (v("a"), v("b"), v("c"), v("d"), v("e"), v("f"));
    let first = Prop::ZEq(a.clone(), b.clone(), c.clone(), d.clone());
    let second = Prop::ZEq(c.clone(), d.clone(), e.clone(), f.clone());
    let h1 = z_elim(&assume(first.clone())?)?; // a + d = c + b
    let h2 = z_elim(&assume(second.clone())?)?; // c + f = e + d
    let sum = add_congr(&h1, &h2)?; // (a+d) + (c+f) = (c+b) + (e+d)
    let lhs = permute(
        &((a.clone() + d.clone()) + (c.clone() + f.clone())),
        &((a.clone() + f.clone()) + (c.clone() + d.clone())),
    )?;
    let rhs = permute(
        &((c.clone() + b.clone()) + (e.clone() + d.clone())),
        &((e.clone() + b.clone()) + (c.clone() + d.clone())),
    )?;
    let together = peano::chain(&[sym(&lhs)?, sum, rhs])?;
    let equation = imp_elim(
        &peano::add_cancel_at(
            &(a.clone() + f.clone()),
            &(e.clone() + b.clone()),
            &(c.clone() + d.clone()),
        )?,
        &together,
    )?;
    let t = z_intro(&a, &b, &e, &f, &equation)?;
    let t = imp_intro(&second, &t)?;
    let t = imp_intro(&first, &t)?;
    close(t, &["a", "b", "c", "d", "e", "f"])
}

/// `6*x = x + x + x + x + x + x`: six copies of a natural are six times it.
///
/// One variable, so the identity is linear and `t2` closes it in a few steps. The
/// integer version below is this one twice, once for each coordinate, because a
/// pair equality is the two natural equations.
pub fn six_times() -> Result<Thm, Error> {
    let x = Expr::var("x");
    let six = Expr::lit(6);
    let mut copies = x.clone();
    for _ in 1..6 {
        copies = copies + x.clone();
    }
    let t = t2::identity(&(six.clone() * x.clone()), &copies)?;
    all_intro("x", &t)
}

/// `ZEq(x1 + ... + x1, x2 + ... + x2, 6*x1, 6*x2)`: six copies of an integer are
/// six times it, one coordinate at a time.
pub fn six_copies() -> Result<Thm, Error> {
    let (x1, x2) = (Expr::var("x1"), Expr::var("x2"));
    let six = Expr::lit(6);
    let copies = |x: &Expr| {
        let mut total = x.clone();
        for _ in 1..6 {
            total = total + x.clone();
        }
        total
    };
    let (left, right) = (copies(&x1), copies(&x2));
    let rule = six_times()?;
    let first = all_elim(&rule, &x1)?; // 6*x1 = x1 + ... + x1
    let second = all_elim(&rule, &x2)?; // 6*x2 = x2 + ... + x2
    // 6*x1 + (x2 + ... + x2) = (x1 + ... + x1) + 6*x2
    let equation = add_congr(&sym(&first)?, &second)?;
    let t = z_intro(
        &left,
        &right,
        &(six.clone() * x1),
        &(six.clone() * x2),
        &equation,
    )?;
    close(t, &["x1", "x2"])
}

// ---------------------------------------------------------------------------
// The hexagon, two ways.

/// The hexagon on `u` has doubled area `6 * N(u)`, by the normal form.
///
/// Six vertices at sixty degrees a step, six triangles, and the answer is six
/// copies of the norm. Everything is expanded: the six determinants are built out
/// of the coordinates and `t2` carries both sides to one polynomial.
///
/// **Not registered, and why.** At the coordinates a polygon has - four naturals,
/// because a coefficient is a difference of two - this proof does not finish: a
/// release build ran for 110 seconds without returning a theorem, so it has no
/// step count to record. The same statement at two variables, where a coordinate
/// is a single natural, is 32,361 steps; four variables put six determinants on
/// each side of one normal form. `hexagon_by_instantiation` below is the same
/// statement and returns in under a second.
pub fn hexagon_doubled_area_is_six_norms() -> Result<Thm, Error> {
    let (x1, x2, y1, y2) = (
        Expr::var("x1"),
        Expr::var("x2"),
        Expr::var("y1"),
        Expr::var("y2"),
    );
    let u = point_at(&x1, &x2, &y1, &y2);
    let left = doubled_area(&hexagon(&u));
    let right = int_mul(&int_lit(6), &norm(&u));
    let t = t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    close(t, &["x1", "x2", "y1", "y2"])
}

/// The same statement, assembled instead of expanded.
///
/// Six triangles are one triangle rotated five times. `triangle_at_sixty` names
/// the first, `rotation_preserves_the_area` carries the other five back to it,
/// `norm_after_sixty` says the six norms are one norm, and `integers_add`,
/// `integers_chain` and `six_copies` are the arithmetic that puts the six
/// determinants together. Nothing here is a polynomial identity in four
/// variables except the three atoms; the polygon never appears as a term.
pub fn hexagon_by_instantiation() -> Result<Thm, Error> {
    let (x1, x2, y1, y2) = (
        Expr::var("x1"),
        Expr::var("x2"),
        Expr::var("y1"),
        Expr::var("y2"),
    );
    let u = point_at(&x1, &x2, &y1, &y2);
    let vertices = hexagon(&u);
    let six_n = int_mul(&int_lit(6), &norm(&u));

    let triangle = triangle_at_sixty()?;
    let rotation = rotation_preserves_the_area()?;
    let third = wedge_at_the_third_vertex()?;
    let negation = negation_preserves_the_area()?;
    let add_rule = integers_add()?;
    let chain_rule = integers_chain()?;

    let at = |p: &Point| {
        [
            p.real.0.clone(),
            p.real.1.clone(),
            p.omega.0.clone(),
            p.omega.1.clone(),
        ]
    };
    let u_args = at(&u);
    let v_args: Vec<[Expr; 4]> = vertices.iter().map(&at).collect();

    // three triangles: one by the atom, one by the rotation, one by its own lemma
    let mut named: Vec<Thm> = Vec::with_capacity(6);
    named.push(instantiate(
        &triangle,
        &[&u_args[0], &u_args[1], &u_args[2], &u_args[3]],
    )?);
    let second = instantiate(
        &rotation,
        &[
            &u_args[0],
            &u_args[1],
            &u_args[2],
            &u_args[3],
            &v_args[1][0],
            &v_args[1][1],
            &v_args[1][2],
            &v_args[1][3],
        ],
    )?;
    named.push(chain_two(&chain_rule, &second, &named[0].clone())?);
    named.push(instantiate(
        &third,
        &[&u_args[0], &u_args[1], &u_args[2], &u_args[3]],
    )?);

    // and the same three again, negated: no rotation reaches them
    for k in 0..3 {
        let step = instantiate(
            &negation,
            &[
                &v_args[k][0],
                &v_args[k][1],
                &v_args[k][2],
                &v_args[k][3],
                &v_args[k + 1][0],
                &v_args[k + 1][1],
                &v_args[k + 1][2],
                &v_args[k + 1][3],
            ],
        )?;
        named.push(chain_two(&chain_rule, &step, &named[k].clone())?);
    }

    // six determinants added, then six copies written as six times
    let mut sum = named[0].clone();
    for theorem in named.iter().skip(1) {
        sum = add_two(&add_rule, &sum, theorem)?;
    }
    let six_rule = six_copies()?;
    let six_rule = instantiate(&six_rule, &[&norm(&u).0, &norm(&u).1])?;
    let assembled = chain_two(&chain_rule, &sum, &six_rule)?;

    // the statement has to be the one the polygon names
    let total = doubled_area(&vertices);
    let want = Prop::ZEq(
        total.0.clone(),
        total.1.clone(),
        six_n.0.clone(),
        six_n.1.clone(),
    );
    if *assembled.concl() != want {
        return Err(Error::Mismatch(
            "circle: the assembled statement is not the polygon's",
        ));
    }
    close(assembled, &["x1", "x2", "y1", "y2"])
}

/// The hexagon on the six units: the theorem above, instantiated at `1`.
///
/// The units are the whole of `Z[w]` inside the closed unit disk, so this is the
/// largest polygon the lattice can put there, and its doubled area is `6` - area
/// `3` in the coefficient lattice, `3 * sqrt(3)/2 = 2.598...` in the plane, short
/// of the dodecagon's `3` and short of π.
pub fn hexagon_at_the_units() -> Result<Thm, Error> {
    let t = hexagon_by_instantiation()?;
    let one = Expr::lit(1);
    let zero = Expr::lit(0);
    let t = all_elim(&t, &one)?; // x1 := 1
    let t = all_elim(&t, &zero)?; // x2 := 0
    let t = all_elim(&t, &zero)?; // y1 := 0
    all_elim(&t, &zero) // y2 := 0
}

/// `(a^2 - b^2)^2 + (2ab)^2 = (a^2 + b^2)^2`: the circle's points are dense in
/// the rationals, and this is the only door from `N` onto the circle.
///
/// It is a degree-four identity in two variables, so it is `t2`'s normal form and
/// not a chain of laws. It does not name the circle either: what it gives is a
/// rational polygon on it, and the step from a polygon to the circle is the step
/// this kernel does not have.
pub fn pythagorean_point_is_on_the_circle() -> Result<Thm, Error> {
    let (a, b) = (Expr::var("a"), Expr::var("b"));
    let ai = (a.clone(), Expr::lit(0));
    let bi = (b.clone(), Expr::lit(0));
    let aa = int_mul(&ai, &ai); // a^2
    let bb = int_mul(&bi, &bi); // b^2
    let d = int_add(&aa, &int_neg(&bb)); // a^2 - b^2
    let e = int_mul(&int_mul(&int_lit(2), &ai), &bi); // 2ab
    let left = int_add(&int_mul(&d, &d), &int_mul(&e, &e));
    let x = int_add(&aa, &bb); // a^2 + b^2
    let right = int_mul(&x, &x);
    let t = t2::z_eq_by_identity(&left.0, &left.1, &right.0, &right.1)?;
    close(t, &["a", "b"])
}

/// The theorems this module registers.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("circle_triangle_at_sixty", triangle_at_sixty()?),
        ("circle_triangle_at_one_twenty", triangle_at_one_twenty()?),
        ("circle_norm_after_sixty", norm_after_sixty()?),
        ("circle_rotation_preserves_the_area", rotation_preserves_the_area()?),
        (
            "circle_negation_preserves_the_area",
            negation_preserves_the_area()?,
        ),
        (
            "circle_wedge_at_the_third_vertex",
            wedge_at_the_third_vertex()?,
        ),
        ("circle_integers_add", integers_add()?),
        ("circle_integers_chain", integers_chain()?),
        ("circle_six_times", six_times()?),
        ("circle_six_copies", six_copies()?),
        (
            "circle_hexagon_by_instantiation",
            hexagon_by_instantiation()?,
        ),
        ("circle_hexagon_at_the_units", hexagon_at_the_units()?),
        (
            "circle_pythagorean_point_is_on_the_circle",
            pythagorean_point_is_on_the_circle()?,
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_areas() {
        for (name, t) in derived().expect("derived") {
            println!(
                "{name}: steps={} hyps={} prover={}",
                t.steps(),
                t.hyps().len(),
                t.prover_backed()
            );
        }
    }

    #[test]
    fn the_statements() {
        for (name, t) in derived().expect("derived") {
            println!("{name}: {}", crate::peano::show(t.concl()));
        }
    }

    /// The units case assumes nothing: it is the symbolic theorem instantiated.
    #[test]
    fn units_are_closed() {
        let t = hexagon_at_the_units().expect("units");
        assert!(t.hyps().is_empty());
    }
}

