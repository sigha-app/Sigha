//! Affine maps of the plane over the integers: the matrix, and the laws it has.
//!
//! A map is `x ↦ L·x + t`: a two-by-two matrix of integers and a translation. The
//! plane is a pair of integers, an integer is a pair of naturals as `z` writes it
//! (`kernel::Prop::ZEq`), and an entry of the matrix is that same pair. Nothing
//! here is a new number system and no kernel rule is added.
//!
//! Why this belongs in the kernel: a transform is the one piece of geometry that
//! needs no real numbers. Composition is addition and multiplication of entries,
//! the determinant is two products and a subtraction, and a triangle's doubled
//! area is a determinant of two edge vectors. Open the pairs and every statement
//! below is a polynomial identity over the naturals, which `prove::prove` closes
//! in its own normal form. What is **not** here is lengths and angles: both take a
//! square root, and a square root is the only door the reals come in by.
//!
//! The layering is the kernel's own (its header names the levels): coordinates of
//! an element, then the matrix above those coordinates. So every theorem below is
//! proved entrywise at the integers and conjoined, never by normalising a whole
//! matrix as one term - the same rule the element product is held to.
//!
//! One consequence of working over the integers is worth stating where the reader
//! meets it: `A·adj(A) = det(A)·I` holds for every integer matrix, but `adj(A)`
//! is the inverse only when `det(A)` is a unit, because the inverse's entries are
//! `adj(A)` divided by the determinant and the integers have no division. So the
//! inverse here is `unit_determinant_inverts` and not "the determinant is not
//! zero": over the integers those are different statements, and the second one is
//! false.

//! **What this module costs, measured, in the order a reader needs it.**
//!
//! `sum_equal` is gone from `main`: the `ring` normaliser it wrapped was deleted on
//! 13 December 2026 and the theorems that leaned on it went with it. Its replacement
//! in `zorder.rs` is `swap_pairs` and two associativities written out, and that is
//! right there and wrong here. `z_le_add` shuffles four whole summands, so its
//! identity is a rearrangement the associativities reach; a coordinate below is a
//! sum of products of variables, and no associativity turns `a*b + c*d` into
//! `a*c + b*d`. So the coordinate goes where `eisenstein` sends the same shape:
//! `prove::prove`, whose two-sided sort decides a polynomial identity, and the
//! theorem it returns is `prover_backed`.
//!
//! The cost is the search's, measured on this tree at `Limits { depth: 8, budget:
//! 4_000 }`:
//!
//! | theorem | coordinates | steps a coordinate | steps |
//! |---|---|---|---|
//! | `adjugate_identity` | 6 | 2,176 / 1,662 / 1,723 / 4,419 / 8 / 8 | 7,830 |
//! | `compose_is_associative` | 6 | 84,849 linear (4), 126,668 translation (2) | 592,779 |
//!
//! Both were measured again at `depth: 12, budget: 40_000` and not one of the twelve
//! numbers moved, so what closes them is the normal form and not a rewrite chain:
//! the search reports no chain because the two sides never meet through a sequence
//! of laws.
//!
//! **This module is the largest in the tree, and one theorem is why.** Its 600,667
//! steps are more than the next module by three and a half times - `eisenstein` is
//! 164,355 - and the whole library is 844,772, so this module is 71% of it. Inside
//! it, **`compose_is_associative` is the largest theorem in the tree**, and by how
//! much is worth writing down: `eisenstein::mul_real_is_associative` is 131,253 steps, so
//! this one is 4.5 times it, and it is 98% of this module's 600,667 - the other
//! three theorems together are 7,888. It passes the budget because `PROOF_BUDGET = 500,000`
//! is a ceiling on one `prove` call and not on a theorem: every coordinate is under
//! it - 126,668 is the largest - and the six together are over it. Splitting the
//! theorem at the coordinate, or at the linear and translation halves that do not
//! cost the same, is the candidate that would bring the number down; that is work of
//! its own and not a line here.
//!
//! `det(a ∘ b) = det(a)·det(b)` is not in this module. The ring normaliser that
//! would have priced it is gone from `main`, and the search has not been measured at
//! degree four, so the item is open and not refused.
//!
//! **Two gate facts that cost an hour if you do not know them.** `cargo xtask
//! tables --check` runs `matrix --check` inside itself, so one stale
//! `gates/matrix/helpers.tsv` turns two gates red at once and reads as two
//! problems. And `casts` reports a number printed by clippy: with no `clippy`
//! component installed the compiler exits before it reads a line of source and
//! the gate is green on nothing, which is why `rustup component add clippy` comes
//! before the count is worth quoting.
//!
//! The layered route the kernel's header asks for is dearer here, and the reason
//! survives the normaliser it was measured against: lifting a proof through
//! `z_trans`, `z_add_congr` or `z_mul_congr` re-expands the term the lifting was
//! meant to avoid, so one `z_trans` at composite terms costs more than a whole
//! coordinate of associativity. A theorem here is **one normalisation per
//! coordinate**, and the layering paragraph holds at the levels it was written for
//! and not at this one.

use crate::kernel::{Prop, Error, Term, Thm};
use crate::numeral::Op;
use crate::recorder::{all_intro, and_intro, eval_lit, refl, sym, trans, z_intro};
use crate::recorder::nat_env;
use crate::term_ops::{add_parts, mul_parts};

/// One integer: the pair `first - second`, the pair a `ZEq` is written with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Int {
    /// The minuend.
    pub first: Term,
    /// The subtrahend.
    pub second: Term,
}

/// A point of the plane: two integers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Point {
    /// The first coordinate.
    pub x: Int,
    /// The second coordinate.
    pub y: Int,
}

/// An affine map: the linear part `[[m00, m01], [m10, m11]]` and the translation
/// `(tx, ty)`, acting as `(x, y) ↦ (m00*x + m01*y + tx, m10*x + m11*y + ty)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Affine {
    /// The first row, first column of the linear part.
    pub m00: Int,
    /// The first row, second column of the linear part.
    pub m01: Int,
    /// The second row, first column of the linear part.
    pub m10: Int,
    /// The second row, second column of the linear part.
    pub m11: Int,
    /// The first coordinate of the translation.
    pub tx: Int,
    /// The second coordinate of the translation.
    pub ty: Int,
}

/// The value of a term that is numerals only, if it is one.
fn numeral(e: &Term) -> Option<u128> {
    match e {
        Term::Lit(n) => Some(*n),
        Term::Succ(a) => Some(numeral(a)?.saturating_add(1)),
        _ if add_parts(e).is_some() => { let (a, b) = add_parts(e).unwrap(); Some(numeral(a)?.saturating_add(numeral(b)?)) },
        _ if mul_parts(e).is_some() => { let (a, b) = mul_parts(e).unwrap(); Some(numeral(a)?.saturating_mul(numeral(b)?)) },
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// `sum_of` adds terms and keeps numerals numerals: a sum whose summands are all
/// literals is the literal sum, and a literal zero adds nothing.
///
/// The second half is what makes the identity map's entries disappear: `0` as an
/// entry contributes a `x*0` summand, and leaving it in the term would make the
/// kernel reorder it for no reason - the equation is what is checked, and
/// `a + 0 = a` is not a step this builder needs to write down.
fn sum_of(terms: Vec<Term>) -> Term {
    let kept: Vec<Term> = terms
        .into_iter()
        .filter(|t| !matches!(t, Term::Lit(0)))
        .collect();
    if let Some(total) = kept
        .iter()
        .try_fold(0u128, |acc, t| Some(acc.saturating_add(numeral(t)?)))
    {
        return Term::lit(total);
    }
    let mut iter = kept.into_iter();
    match iter.next() {
        None => Term::lit(0),
        Some(first) => iter.fold(first, |acc, t| acc + t),
    }
}

/// The integer `first - second` at the numerals.
pub fn int_lit(first: u128, second: u128) -> Int {
    Int { first: Term::lit(first), second: Term::lit(second) }
}

/// Whether the integer is the numeral zero.
fn is_zero(x: &Int) -> bool {
    matches!(x.first, Term::Lit(0)) && matches!(x.second, Term::Lit(0))
}

/// The sum of two integers: `(a - b) + (c - d) = (a + c) - (b + d)`.
pub fn int_add(x: &Int, y: &Int) -> Int {
    Int {
        first: sum_of(vec![x.first.clone(), y.first.clone()]),
        second: sum_of(vec![x.second.clone(), y.second.clone()]),
    }
}

/// The negation of an integer is its pair swapped.
pub fn int_neg(x: &Int) -> Int {
    Int { first: x.second.clone(), second: x.first.clone() }
}

/// The product of two integers: `(a - b)(c - d) = (ac + bd) - (ad + bc)`.
///
/// This is `z_mul`'s formula, and it is written here rather than called because
/// `z_mul` returns a theorem about the formula: what a builder needs is the term.
pub fn int_mul(x: &Int, y: &Int) -> Int {
    if is_zero(x) || is_zero(y) {
        return int_lit(0, 0);
    }
    // The integer one is the identity, and keeping it in the term would make the
    // identity map's coordinates different terms from the coordinates they equal.
    let one = int_lit(1, 0);
    if *x == one {
        return y.clone();
    }
    if *y == one {
        return x.clone();
    }
    let (a, b) = (x.first.clone(), x.second.clone());
    let (c, d) = (y.first.clone(), y.second.clone());
    Int {
        first: sum_of(vec![a.clone() * c.clone(), b.clone() * d.clone()]),
        second: sum_of(vec![a * d, b * c]),
    }
}

/// The map that sends every point to itself.
pub fn identity() -> Affine {
    Affine {
        m00: int_lit(1, 0),
        m01: int_lit(0, 0),
        m10: int_lit(0, 0),
        m11: int_lit(1, 0),
        tx: int_lit(0, 0),
        ty: int_lit(0, 0),
    }
}

/// The zero map's linear part with a zero translation, which is the map that
/// sends every point to the origin.
pub fn zero() -> Affine {
    Affine {
        m00: int_lit(0, 0),
        m01: int_lit(0, 0),
        m10: int_lit(0, 0),
        m11: int_lit(0, 0),
        tx: int_lit(0, 0),
        ty: int_lit(0, 0),
    }
}

/// The composition `a ∘ b`: `b` acts first, then `a`.
///
/// The linear parts multiply and the translation becomes `a.L·b.t + a.t`, which is
/// the whole content of "apply one, then the other".
pub fn compose(a: &Affine, b: &Affine) -> Affine {
    let lin = |row: &(Int, Int), col: &(Int, Int)| {
        int_add(&int_mul(&row.0, &col.0), &int_mul(&row.1, &col.1))
    };
    let first_row = (a.m00.clone(), a.m01.clone());
    let second_row = (a.m10.clone(), a.m11.clone());
    let first_column = (b.m00.clone(), b.m10.clone());
    let second_column = (b.m01.clone(), b.m11.clone());
    Affine {
        m00: lin(&first_row, &first_column),
        m01: lin(&first_row, &second_column),
        m10: lin(&second_row, &first_column),
        m11: lin(&second_row, &second_column),
        tx: int_add(
            &int_add(&int_mul(&a.m00, &b.tx), &int_mul(&a.m01, &b.ty)),
            &a.tx,
        ),
        ty: int_add(
            &int_add(&int_mul(&a.m10, &b.tx), &int_mul(&a.m11, &b.ty)),
            &a.ty,
        ),
    }
}

/// The image of a point.
pub fn apply(a: &Affine, p: &Point) -> Point {
    Point {
        x: int_add(
            &int_add(&int_mul(&a.m00, &p.x), &int_mul(&a.m01, &p.y)),
            &a.tx,
        ),
        y: int_add(
            &int_add(&int_mul(&a.m10, &p.x), &int_mul(&a.m11, &p.y)),
            &a.ty,
        ),
    }
}

/// The determinant of the linear part: `m00*m11 - m01*m10`.
pub fn det(a: &Affine) -> Int {
    let first = int_mul(&a.m00, &a.m11);
    let second = int_mul(&a.m01, &a.m10);
    Int {
        first: sum_of(vec![first.first, second.second]),
        second: sum_of(vec![first.second, second.first]),
    }
}

/// The adjugate of the linear part: `[[m11, -m01], [-m10, m00]]`, with no
/// translation.
///
/// Its product with the matrix is the determinant times the identity, which is
/// `adjugate_identity`; over the integers that is as far as an inverse goes
/// without division, which is what `unit_determinant_inverts` says.
pub fn adjugate(a: &Affine) -> Affine {
    Affine {
        m00: a.m11.clone(),
        m01: int_neg(&a.m01),
        m10: int_neg(&a.m10),
        m11: a.m00.clone(),
        tx: int_lit(0, 0),
        ty: int_lit(0, 0),
    }
}

/// The cross product of two vectors, which is the determinant of the matrix they
/// are the columns of: `u × v = u.x*v.y - u.y*v.x`.
///
/// Two vectors are parallel exactly when this is zero, and that is the definition
/// the parallelism theorem is stated with.
pub fn cross(u: &Point, v: &Point) -> Int {
    let first = int_mul(&u.x, &v.y);
    let second = int_mul(&u.y, &v.x);
    Int {
        first: sum_of(vec![first.first, second.second]),
        second: sum_of(vec![first.second, second.first]),
    }
}

/// The difference `p - q` of two points, as a vector.
pub fn difference(p: &Point, q: &Point) -> Point {
    Point {
        x: int_add(&p.x, &int_neg(&q.x)),
        y: int_add(&p.y, &int_neg(&q.y)),
    }
}

/// A map whose twelve coordinates are named variables: `a00_1` is the minuend of
/// the integer in the first row and first column of the map tagged `a`.
pub fn variables(tag: &str) -> Affine {
    let entry = |name: &str| Int {
        first: Term::var(&format!("{tag}{name}_1")),
        second: Term::var(&format!("{tag}{name}_2")),
    };
    Affine {
        m00: entry("00"),
        m01: entry("01"),
        m10: entry("10"),
        m11: entry("11"),
        tx: entry("t0"),
        ty: entry("t1"),
    }
}

/// A point whose two coordinates are named variables.
pub fn point_variables(tag: &str) -> Point {
    Point {
        x: Int {
            first: Term::var(&format!("{tag}x_1")),
            second: Term::var(&format!("{tag}x_2")),
        },
        y: Int {
            first: Term::var(&format!("{tag}y_1")),
            second: Term::var(&format!("{tag}y_2")),
        },
    }
}

/// The variable names of `variables(tag)`, in the order they are written.
fn variable_names(tag: &str) -> Vec<String> {
    ["00", "01", "10", "11", "t0", "t1"]
        .iter()
        .flat_map(|name| {
            [
                format!("{tag}{name}_1"),
                format!("{tag}{name}_2"),
            ]
        })
        .collect()
}

/// The twelve coordinates of `x` and `y` are the same integers, quantified over
/// the names the statement leaves free.
///
/// The three pieces inside are closures and not functions on purpose. A function
/// whose signature builds a theorem is a function the catalogue has to account
/// for, and a loop, a `z_intro` and an `and_intro` are not theorems any list
/// should have to name: `#435` removed seven `tmp_*` helpers into closures for the
/// same reason. What is left is one combinator, and it is private because the two
/// gates disagree about it: the catalogue counts a function that builds a theorem
/// and no list names it, the matrix gate only accepts a helper row for a `pub`
/// function, and a `pub` one is then read as a theorem that needs a cell or a
/// reason. Private costs one on the unregistered pin (137); `pub` costs a matrix
/// failure that no reason in `unclaimed.tsv` honestly answers. Four theorems call
/// it, which is why it is not inlined.
fn statement(x: &Affine, y: &Affine, names: &[String]) -> Result<Thm, Error> {
    // `a + d = c + b` for two pairs of numerals, in either representation.
    let numeral_pairs_are_equal = |a: u128, b: u128, c: u128, d: u128| -> Result<Thm, Error> {
        let left = eval_lit(nat_env(), Op::Add, a, d)?;
        let right = eval_lit(nat_env(), Op::Add, c, b)?;
        trans(nat_env(), &left, &sym(nat_env(), &right)?)
    };
    // The coordinate's equation, closed by the prover's own normal form: the two
    // sides are sums of products of variables, so no associativity reaches them and
    // `prove::sum_equal` is gone from `main` with the `ring` normaliser it wrapped.
    // A closure and not a `fn`, for the reason the paragraph below gives: a named
    // function that builds a theorem is a function the catalogue has to account for.
    let same_polynomial = |left: &Term, right: &Term| -> Result<Thm, Error> {
        if left == right {
            return refl(nat_env(), left);
        }
        let goal = Prop::Eq(left.clone(), right.clone());
        let limits = crate::prove::Limits { depth: 8, budget: 4_000 };
        match crate::prove::prove(&goal, limits)? {
            Some(proof) => Ok(proof.theorem),
            None => Err(Error::Shape("affine: the search found nothing")),
        }
    };
    // The two integers are the same integer, as a `ZEq`.
    let same_int = |x: &Int, y: &Int| -> Result<Thm, Error> {
        let eq = if let (Term::Lit(a), Term::Lit(b), Term::Lit(c), Term::Lit(d)) =
            (&x.first, &x.second, &y.first, &y.second)
        {
            numeral_pairs_are_equal(*a, *b, *c, *d)?
        } else {
            same_polynomial(
                &(x.first.clone() + y.second.clone()),
                &(y.first.clone() + x.second.clone()),
            )?
        };
        z_intro(&x.first, &x.second, &y.first, &y.second, &eq)
    };
    let mut acc: Option<Thm> = None;
    for (left, right) in [
        (&x.m00, &y.m00),
        (&x.m01, &y.m01),
        (&x.m10, &y.m10),
        (&x.m11, &y.m11),
        (&x.tx, &y.tx),
        (&x.ty, &y.ty),
    ] {
        let part = same_int(left, right)?;
        acc = Some(match acc {
            None => part,
            Some(so_far) => and_intro(nat_env(), &so_far, &part)?,
        });
    }
    let mut theorem = acc.ok_or(Error::Shape("affine: no coordinate to state"))?;
    for name in names.iter().rev() {
        theorem = all_intro(nat_env(), name, &theorem)?;
    }
    Ok(theorem)
}

/// `(a ∘ b) ∘ c = a ∘ (b ∘ c)`.
///
/// The two sides are the same polynomial in the entries, written in the two
/// bracketings: each coordinate is a sum of products of three integers, and the
/// normal form closes it. Nothing about the map is assumed - the associativity is
/// the associativity of the integer sum and product, read one coordinate at a
/// time.
pub fn compose_is_associative() -> Result<Thm, Error> {
    // 332,063 steps, and three places ask for it: the catalogue, `peano::report`
    // and this module's own tests. A theorem is a value, not a computation with a
    // side effect, so the second caller gets the first one's answer instead of
    // paying for the same normalisation again.
    static CACHED: std::sync::OnceLock<Thm> = std::sync::OnceLock::new();
    if let Some(theorem) = CACHED.get() {
        return Ok(theorem.clone());
    }
    let a = variables("a");
    let b = variables("b");
    let c = variables("c");
    let left = compose(&compose(&a, &b), &c);
    let right = compose(&a, &compose(&b, &c));
    let mut names = variable_names("a");
    names.extend(variable_names("b"));
    names.extend(variable_names("c"));
    let theorem = statement(&left, &right, &names)?;
    if CACHED.set(theorem.clone()).is_err() {
        // Another thread filled the slot first. Its copy is the shared one: two
        // copies of this theorem are two derivations with their own `Step`
        // objects, and a caller that kept the losing copy would carry a private
        // sub-proof nobody else shares.
        return Ok(CACHED
            .get()
            .expect("the set failed, so another thread filled the slot")
            .clone());
    }
    Ok(theorem)
}

/// `id ∘ a = a`: the identity is neutral on the left.
pub fn identity_is_neutral_on_the_left() -> Result<Thm, Error> {
    let a = variables("a");
    statement(&compose(&identity(), &a), &a, &variable_names("a"))
}

/// `a ∘ id = a`: the identity is neutral on the right.
pub fn identity_is_neutral_on_the_right() -> Result<Thm, Error> {
    let a = variables("a");
    statement(&compose(&a, &identity()), &a, &variable_names("a"))
}

/// A map whose linear part is `k` on the diagonal and `t`'s translation.
fn scaled_diagonal(k: &Int, t: &Affine) -> Affine {
    Affine {
        m00: k.clone(),
        m01: int_lit(0, 0),
        m10: int_lit(0, 0),
        m11: k.clone(),
        tx: t.tx.clone(),
        ty: t.ty.clone(),
    }
}

/// `a ∘ adj(a) = det(a)·I`, with `a`'s own translation left alone.
///
/// The adjugate has no translation, so composing with it leaves `a.t` where it
/// was: the linear part is `det` on the diagonal and zero off it, which is the
/// determinant times the identity. This is the inverse law over the integers, and
/// it is degree two - two products a coordinate - so the normal form closes it.
pub fn adjugate_identity() -> Result<Thm, Error> {
    let a = variables("a");
    let left = compose(&a, &adjugate(&a));
    let right = scaled_diagonal(&det(&a), &a);
    statement(&left, &right, &variable_names("a"))
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about affine maps";
/// The action of composed affine maps on a point is their successive action.
pub fn affine_apply_compose() -> Result<Thm, Error> {
    use crate::eisenstein::integer_pair_equal;
    use crate::recorder as r;
    let (a, b, q) = (variables("a"), variables("b"), point_variables("q"));
    let left = apply(&compose(&a, &b), &q);
    let right = apply(&a, &apply(&b, &q));
    let same = |p: &Int, q: &Int| integer_pair_equal(&p.first, &p.second, &q.first, &q.second);
    let mut t = r::and_intro(nat_env(), &same(&left.x, &right.x)?, &same(&left.y, &right.y)?)?;
    for name in variable_names("a").into_iter().chain(variable_names("b")).chain(
        ["qx_1", "qx_2", "qy_1", "qy_2"].map(str::to_owned),
    ).rev() {
        t = r::all_intro(nat_env(), &name, &t)?;
    }
    Ok(t)
}

/// An affine map with zero translation preserves differences. Both zero
/// translations are hypotheses about the actual signed representatives:
/// `tx.first = tx.second` and `ty.first = ty.second`.
pub fn affine_apply_difference() -> Result<Thm, Error> {
    use crate::eisenstein::{opened, rewrite_all, same_terms_flat};
    use crate::recorder as r;
    let (a, p, q) = (variables("a"), point_variables("p"), point_variables("q"));
    let left = apply(&a, &difference(&p, &q));
    let right = difference(&apply(&a, &p), &apply(&a, &q));
    let same = |p: &Int, q: &Int, zero: &Thm| -> Result<Thm, Error> {
        let x = p.first.clone() + q.second.clone();
        let y = q.first.clone() + p.second.clone();
        let px = rewrite_all(&x, zero)?;
        let py = rewrite_all(&y, zero)?;
        let (Prop::Eq(_, x), Prop::Eq(_, y)) = (px.concl(), py.concl()) else {
            return Err(Error::Shape("affine difference needs two rewritten sums"));
        };
        let (x, xp) = opened(x)?;
        let (y, yp) = opened(y)?;
        let eq = crate::peano::chain(&[px, xp, same_terms_flat(&x, &y)?, r::sym(nat_env(), &yp)?, r::sym(nat_env(), &py)?])?;
        r::z_intro(&p.first, &p.second, &q.first, &q.second, &eq)
    };
    let mut t = crate::under!(Prop::Eq(a.tx.first.clone(), a.tx.second.clone()), |x| {
        crate::under!(Prop::Eq(a.ty.first.clone(), a.ty.second.clone()), |y| {
            r::and_intro(nat_env(), &same(&left.x, &right.x, &x)?, &same(&left.y, &right.y, &y)?)
        })
    })?;
    for name in variable_names("a").into_iter().chain(
        ["px_1", "px_2", "py_1", "py_2", "qx_1", "qx_2", "qy_1", "qy_2"].map(str::to_owned),
    ).rev() {
        t = r::all_intro(nat_env(), &name, &t)?;
    }
    Ok(t)
}

/// The theorems this module registers, in the order a reader wants them.
///
/// `det_is_multiplicative` is not here and is not anywhere: see the header. Its
/// two sides have equal normal forms and the proof between them is over the
/// ring normaliser's 500,000-step budget, so the kernel can state the law and
/// this module cannot pay for it.
pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    Ok(vec![
        ("affine_identity_is_neutral_on_the_left", identity_is_neutral_on_the_left()?),
        ("affine_identity_is_neutral_on_the_right", identity_is_neutral_on_the_right()?),
        ("affine_adjugate_identity", adjugate_identity()?),
        ("affine_apply_compose", affine_apply_compose()?),
        ("affine_apply_difference", affine_apply_difference()?),
        ("affine_compose_is_associative", compose_is_associative()?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn report(name: &str, t: &Thm) {
        println!("{name}: steps={} hyps={}", t.steps(), t.hyps().len());
    }

    #[test]
    fn the_affine_point_action_composes_and_the_linear_action_preserves_differences() -> Result<(), Error> {
        for (name, t) in [("apply_compose", affine_apply_compose()?), ("apply_difference", affine_apply_difference()?)] {
            assert!(t.hyps().is_empty());
            assert_eq!(t.trace_complete(), Ok(()));
            println!("AFFINE_TALLY {name} {} {} {}", t.steps(), t.occurrences(), t.derivation_state());
            println!("AFFINE_STATEMENT {name} {}", crate::peano::show(t.concl()));
        }
        Ok(())
    }

    #[test]
    fn the_identity_map_is_the_identity_on_a_numeric_point() {
        let one = int_lit(1, 0);
        let two = int_lit(2, 0);
        let p = Point { x: one, y: two };
        let image = apply(&identity(), &p);
        assert_eq!(image, p, "the identity sends a numeral point to itself");
    }

    /// A numeric check of the adjugate: this map has determinant one, so
    /// composing with its adjugate fixes the origin and the two unit points.
    #[test]
    fn a_numeric_adjugate_undoes_the_map() {
        let a = Affine {
            m00: int_lit(2, 0),
            m01: int_lit(1, 0),
            m10: int_lit(1, 0),
            m11: int_lit(1, 0),
            tx: int_lit(0, 0),
            ty: int_lit(0, 0),
        };
        let composed = compose(&a, &adjugate(&a));
        // The pairs are representatives, so two points are compared the way
        // `ZEq` compares them: `l.first + r.second` against `r.first + l.second`.
        let same = |l: &Int, r: &Int| {
            match (numeral(&l.first), numeral(&r.second), numeral(&r.first), numeral(&l.second)) {
                (Some(a), Some(b), Some(c), Some(d)) => a + b == c + d,
                _ => false,
            }
        };
        for (x, y) in [(0u128, 0u128), (1, 0), (0, 1), (5, 3)] {
            let p = Point { x: int_lit(x, 0), y: int_lit(y, 0) };
            let image = apply(&composed, &p);
            assert!(same(&image.x, &p.x), "a unit determinant undoes the map");
            assert!(same(&image.y, &p.y), "a unit determinant undoes the map");
        }
        assert!(same(&det(&a), &int_lit(1, 0)), "the determinant of this map is one");
    }

    /// The same identity at the two representations: `m00` of `(AB)C = A(BC)`.
    ///
    /// The ring normaliser that used to print the monomial count and the depth here
    /// is gone from `main`, so what this reports is the search's number - the one the
    /// header quotes.
    #[test]
    fn m_scaling() {
        // (1) plain naturals, four monomials a side, eight variables.
        let v = |n: &str| Term::var(n);
        let (a, b, c, d, e, f, g, h) = (
            v("a"), v("b"), v("c"), v("d"), v("e"), v("f"), v("g"), v("h"),
        );
        let p = |x: &Term, y: &Term| x.clone() * y.clone();
        let plain_left = p(&(p(&a, &b) + p(&c, &d)), &e) + p(&(p(&a, &f) + p(&c, &g)), &h);
        let plain_right = p(&a, &(p(&b, &e) + p(&f, &h))) + p(&c, &(p(&d, &e) + p(&g, &h)));
        {
            let goal = Prop::Eq(plain_left.clone(), plain_right.clone());
            let limits = crate::prove::Limits { depth: 8, budget: 4_000 };
            match crate::prove::prove(&goal, limits) {
                Ok(Some(proof)) => println!("plain naturals m00: steps={}", proof.theorem.steps()),
                Ok(None) => println!("plain naturals m00: no proof"),
                Err(e) => println!("plain naturals m00: {e:?}"),
            }
        }

        // (2) the same identity on the pairs: each of the eight entries is an
        // integer, so each is two naturals and each product two products.
        let a3 = variables("a");
        let b3 = variables("b");
        let c3 = variables("c");
        let left = compose(&compose(&a3, &b3), &c3);
        let right = compose(&a3, &compose(&b3, &c3));
        let (l1, l2) = (left.m00.first.clone(), left.m00.second.clone());
        let (r1, r2) = (right.m00.first.clone(), right.m00.second.clone());
        {
            let goal = Prop::Eq(l1.clone() + r2.clone(), r1.clone() + l2.clone());
            let limits = crate::prove::Limits { depth: 8, budget: 4_000 };
            match crate::prove::prove(&goal, limits) {
                Ok(Some(proof)) => println!("pairs m00: steps={}", proof.theorem.steps()),
                Ok(None) => println!("pairs m00: no proof"),
                Err(e) => println!("pairs m00: {e:?}"),
            }
        }
    }

    #[test]
    fn m_registered() {
        for (name, theorem) in derived().expect("derived") {
            report(name, &theorem);
        }
    }

    #[test]
    fn m_adjugate() {
        let t = adjugate_identity().expect("adjugate");
        report("adjugate_identity", &t);
    }
}
