//! The order on the integers.
//!
//! `z.rs` has the equality of two pairs of naturals and the arithmetic on them,
//! and no order: `ZEq(a, b, c, d)` says `a + d = c + b`, and nothing there says
//! which of two integers is larger. This module is that order.
//!
//! `a - b` is at most `c - d` exactly when the difference is not negative, and
//! in the pair representation that is `a + d <= c + b`: the kernel's own `<=`
//! between two sums, with the witness it already takes (`Prop::Le(a + d, c + b,
//! k)` is `(a + d) + k = c + b`). No rule is added, nothing is assumed, and the
//! three trusted lists do not move.
//!
//! What is here: the order is reflexive, antisymmetric, total, and compatible
//! with addition and with multiplication by a natural. Every proof ends in
//! `le_intro`. The two compatibility proofs shuffle summands with `swap_pairs`
//! and the two associativities written out - `sum_equal` is gone from this file,
//! so nothing here is a normal form a search found.

use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::{add_congr, all_elim, all_intro, and_intro, assume, exists_elim, exists_intro, imp_elim, imp_intro, le_elim, le_intro, mul_congr, or_elim, or_intro_left, or_intro_right, refl, sym, z_intro};
use crate::order;
use crate::peano;
use crate::total;
use crate::recorder::nat_env;

/// `ZLe(a, b, c, d, k)`: `a - b` is at most `c - d`, and `k` is the difference.
///
/// Written as the kernel's `<=` on the two sums, so the witness is the same
/// witness `le_intro` takes and the statement is a `Prop` the kernel already
/// has: nothing here is a new relation.
pub fn zle(a: &Term, b: &Term, c: &Term, d: &Term, k: &Term) -> Prop {
    Prop::Le(a.clone() + d.clone(), c.clone() + b.clone(), k.clone())
}

/// The two sides of `ZLe`, as the `<=` the kernel sees.
fn sides(a: &Term, b: &Term, c: &Term, d: &Term) -> (Term, Term) {
    (a.clone() + d.clone(), c.clone() + b.clone())
}

/// `forall a b. ZLe(a, b, a, b, 0)`: an integer is at most itself.
pub fn z_le_refl(a: &Term, b: &Term) -> Result<Thm, Error> {
    let (left, right) = sides(a, b, a, b);
    let zero = Term::lit(0);
    let eq = peano::add_zero_at(&left)?; // (a + b) + 0 = (a + b)
    let le = le_intro(nat_env(), &left, &right, &zero, &eq)?;
    let t = all_intro(nat_env(), "b", &le)?;
    all_intro(nat_env(), "a", &t)
}

/// `forall a b c d k j. ZLe(a, b, c, d, k) -> ZLe(c, d, a, b, j) -> ZEq(a, b, c, d)`:
/// two integers each at most the other are the same integer.
///
/// The two witnesses are in hand, so nothing is chosen: `<=` on the naturals is
/// antisymmetric (`order::le_antisym_at`), which gives `a + d = c + b`, and that
/// is the pair equality `z_intro` takes.
pub fn z_le_antisym(
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    k: &Term,
    j: &Term,
) -> Result<Thm, Error> {
    let first = assume(nat_env(), zle(a, b, c, d, k))?;
    let second = assume(nat_env(), zle(c, d, a, b, j))?;
    let (left, right) = sides(a, b, c, d);
    let antisym = order::le_antisym_at(&left, &right, k, j)?;
    let eq = imp_elim(nat_env(), &imp_elim(nat_env(), &antisym, &first)?, &second)?; // a + d = c + b
    let same = z_intro(a, b, c, d, &eq)?;
    let t = imp_intro(nat_env(), &zle(c, d, a, b, j), &same)?;
    let t = imp_intro(nat_env(), &zle(a, b, c, d, k), &t)?;
    let t = all_intro(nat_env(), "j", &t)?;
    let t = all_intro(nat_env(), "k", &t)?;
    let t = all_intro(nat_env(), "d", &t)?;
    let t = all_intro(nat_env(), "c", &t)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `forall a b k. ZLe(a, b, 0, 0, k) -> ZLe(0, 0, b, a, k)`: the negation of an
/// integer at most zero is at least zero.
///
/// `a - b <= 0` is `a + 0 <= 0 + b`, and `-(a - b)` is `b - a`, whose own reading
/// is `0 + a <= b + 0`. The two statements are the same `a <= b` with the zero
/// clauses on opposite ends, so the proof is two commutations and no arithmetic.
pub fn z_le_neg(a: &Term, b: &Term, k: &Term) -> Result<Thm, Error> {
    let h = assume(nat_env(), zle(a, b, &Term::lit(0), &Term::lit(0), k))?;
    let moved_left = crate::order::le_congr_left(&sym(nat_env(), &peano::add_comm_at(a, &Term::lit(0))?)?, &h)?;
    let moved = crate::order::le_congr_right(&moved_left, &peano::add_comm_at(&Term::lit(0), b)?)?;
    let t = imp_intro(nat_env(), &zle(a, b, &Term::lit(0), &Term::lit(0), k), &moved)?;
    let t = all_intro(nat_env(), "k", &t)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `forall a b c d e f k j. ZLe(a, b, c, d, k) -> ZLe(c, d, e, f, j) ->
/// ZLe(a, b, e, f, k + j)`: the order is transitive, witnesses added.
///
/// The two premises read `(a + d) + k = c + b` and `(c + f) + j = e + d`. Adding
/// `b` to the second puts `c + b` on its left, and the first replaces that with
/// `(a + d) + k`; the two sides are then the same five summands with a `d` carried
/// at the end of each, and `add_cancel_at` drops it. What is left is
/// `e + b = (a + k) + (f + j)`, which is the claim's equation read backwards with
/// the two witnesses added.
///
/// Every step is a named permutation of the same sum: two associativities to take
/// a sum of three apart, the summand that moves in the middle, and two to put it
/// back together. Nothing here is normalised and nothing is searched.
// Eight terms are the rule's own statement: a, b, c, d, e, f and the two witnesses.
// A struct would rename them at the one call site that names the law.
#[allow(clippy::too_many_arguments)]
pub fn z_le_trans(
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    e: &Term,
    f: &Term,
    k: &Term,
    j: &Term,
) -> Result<Thm, Error> {
    let first = assume(nat_env(), zle(a, b, c, d, k))?;
    let second = assume(nat_env(), zle(c, d, e, f, j))?;
    let h1 = le_elim(nat_env(), &first)?; // (a + d) + k = c + b
    let h2 = le_elim(nat_env(), &second)?; // (c + f) + j = e + d
    let cf = c.clone() + f.clone();
    let fj = f.clone() + j.clone();
    let (ak, eb) = (a.clone() + k.clone(), e.clone() + b.clone());
    let akfj = ak.clone() + fj.clone();

    // `(e + d) + b = (e + b) + d`: the `d` the cancellation will drop, carried to
    // the end of the right side.
    let right_moved = peano::chain(&[
        peano::add_assoc_at(e, d, b)?, // (e+d)+b = e+(d+b)
        add_congr(nat_env(), &refl(nat_env(), e)?, &peano::add_comm_at(d, b)?)?, // = e+(b+d)
        sym(nat_env(), &peano::add_assoc_at(e, b, d)?)?, // = (e+b)+d
    ])?;
    // `((c + f) + j) + b = (c + b) + (f + j)`: the second premise's left side,
    // widened by `b` and regrouped so that `c + b` is one summand.
    let reshaped = peano::chain(&[
        peano::add_assoc_at(&cf, j, b)?, // ((c+f)+j)+b = (c+f)+(j+b)
        add_congr(nat_env(), &refl(nat_env(), &cf)?, &peano::add_comm_at(j, b)?)?, // = (c+f)+(b+j)
        sym(nat_env(), &peano::add_assoc_at(&cf, b, j)?)?, // = ((c+f)+b)+j
        add_congr(nat_env(), &peano::add_assoc_at(c, f, b)?, &refl(nat_env(), j)?)?, // = (c+(f+b))+j
        add_congr(nat_env(), 
            &add_congr(nat_env(), &refl(nat_env(), c)?, &peano::add_comm_at(f, b)?)?,
            &refl(nat_env(), j)?,
        )?, // = (c+(b+f))+j
        add_congr(nat_env(), &sym(nat_env(), &peano::add_assoc_at(c, b, f)?)?, &refl(nat_env(), j)?)?, // = ((c+b)+f)+j
        peano::add_assoc_at(&(c.clone() + b.clone()), f, j)?, // = (c+b)+(f+j)
    ])?;
    // `((a + d) + k) + (f + j) = ((a + k) + (f + j)) + d`: the same sum with the
    // `d` carried to the end, so it can be cancelled against the one above.
    let moved = peano::chain(&[
        add_congr(nat_env(), &peano::add_assoc_at(a, d, k)?, &refl(nat_env(), &fj)?)?, // (a+(d+k))+(f+j)
        add_congr(nat_env(), 
            &add_congr(nat_env(), &refl(nat_env(), a)?, &peano::add_comm_at(d, k)?)?,
            &refl(nat_env(), &fj)?,
        )?, // = (a+(k+d))+(f+j)
        add_congr(nat_env(), &sym(nat_env(), &peano::add_assoc_at(a, k, d)?)?, &refl(nat_env(), &fj)?)?, // = ((a+k)+d)+(f+j)
        peano::add_assoc_at(&ak, d, &fj)?, // = (a+k)+(d+(f+j))
        add_congr(nat_env(), &refl(nat_env(), &ak)?, &peano::add_comm_at(d, &fj)?)?, // = (a+k)+((f+j)+d)
        sym(nat_env(), &peano::add_assoc_at(&ak, &fj, d)?)?, // = ((a+k)+(f+j))+d
    ])?;

    // `(e + d) + b` widened from the second premise, then the two left sides
    // rewritten until they are the same five summands plus a `d` on each.
    let widened = add_congr(nat_env(), &h2, &refl(nat_env(), b)?)?; // ((c+f)+j)+b = (e+d)+b
    let left_chain = peano::chain(&[
        reshaped,
        add_congr(nat_env(), &sym(nat_env(), &h1)?, &refl(nat_env(), &fj)?)?, // (c+b)+(f+j) = ((a+d)+k)+(f+j)
        moved,
    ])?;
    let both = peano::chain(&[sym(nat_env(), &widened)?, left_chain])?; // (e+d)+b = ((a+k)+(f+j))+d
    let same = peano::chain(&[sym(nat_env(), &right_moved)?, both])?; // (e+b)+d = ((a+k)+(f+j))+d
    let dropped = imp_elim(nat_env(), &peano::add_cancel_at(&eb, &akfj, d)?, &same)?; // e+b = (a+k)+(f+j)

    // `(a + k) + (f + j) = (a + f) + (k + j)`: the witnesses gathered into the one
    // sum the claim carries.
    let reordered = peano::chain(&[
        peano::add_assoc_at(a, k, &fj)?, // (a+k)+(f+j) = a+(k+(f+j))
        add_congr(nat_env(), &refl(nat_env(), a)?, &sym(nat_env(), &peano::add_assoc_at(k, f, j)?)?)?, // = a+((k+f)+j)
        add_congr(nat_env(), 
            &refl(nat_env(), a)?,
            &add_congr(nat_env(), &peano::add_comm_at(k, f)?, &refl(nat_env(), j)?)?,
        )?, // = a+((f+k)+j)
        add_congr(nat_env(), &refl(nat_env(), a)?, &peano::add_assoc_at(f, k, j)?)?, // = a+(f+(k+j))
        sym(nat_env(), &peano::add_assoc_at(a, f, &(k.clone() + j.clone()))?)?, // = (a+f)+(k+j)
    ])?;
    let goal = sym(nat_env(), &peano::chain(&[dropped, reordered])?)?; // (a+f)+(k+j) = e+b
    let witness = k.clone() + j.clone();
    let le = le_intro(nat_env(), &(a.clone() + f.clone()), &eb, &witness, &goal)?;
    let t = imp_intro(nat_env(), &zle(c, d, e, f, j), &le)?;
    let t = imp_intro(nat_env(), &zle(a, b, c, d, k), &t)?;
    let t = all_intro(nat_env(), "j", &t)?;
    let t = all_intro(nat_env(), "k", &t)?;
    let t = all_intro(nat_env(), "f", &t)?;
    let t = all_intro(nat_env(), "e", &t)?;
    let t = all_intro(nat_env(), "d", &t)?;
    let t = all_intro(nat_env(), "c", &t)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `forall a b c d. (exists k. ZLe(a, b, c, d, k)) or (exists k. ZLe(c, d, a, b, k))`:
/// the order on the integers is total.
///
/// `<=` on the naturals is total (`total::le_total`), and the two disjuncts it
/// gives are the two disjuncts here once each equation is read as the `<=` it
/// is. Nothing is decided: whichever witness the naturals hand over is the one
/// the disjunction carries.
pub fn z_le_total() -> Result<Thm, Error> {
    let (a, b, c, d) = (
        Term::var("a"),
        Term::var("b"),
        Term::var("c"),
        Term::var("d"),
    );
    let (left, right) = sides(&a, &b, &c, &d);
    let left_body = zle(&a, &b, &c, &d, &Term::var("k"));
    let right_body = zle(&c, &d, &a, &b, &Term::var("k"));
    let goal_left = Prop::Exists("k".to_string(), Box::new(left_body.clone()));
    let goal_right = Prop::Exists("k".to_string(), Box::new(right_body.clone()));

    let total = all_elim(nat_env(), &all_elim(nat_env(), &total::le_total()?, &left)?, &right)?;
    let (p, q) = match total.concl() {
        Prop::Or(p, q) => ((*p).clone(), (*q).clone()),
        _ => return Err(Error::Shape("z_le_total needs a disjunction")),
    };

    // The left disjunct: `(a + d) + k = c + b` is `ZLe(a, b, c, d, k)`.
    let left_branch = {
        let assumed = assume(nat_env(), *p.clone())?;
        let k = Term::var("__k");
        let body = Prop::Eq(left.clone() + k.clone(), right.clone());
        let h = assume(nat_env(), body.clone())?;
        let le = le_intro(nat_env(), &left, &right, &k, &h)?; // ZLe(a, b, c, d, __k)
        let witness = exists_intro(nat_env(), &left_body, "k", &k, &le)?;
        let reached = or_intro_left(nat_env(), &witness, &goal_right)?;
        let opened = exists_elim(nat_env(), &assumed, "__k", &reached)?;
        imp_intro(nat_env(), &p, &opened)?
    };

    // The right disjunct, the same way round.
    let right_branch = {
        let assumed = assume(nat_env(), *q.clone())?;
        let k = Term::var("__k");
        let body = Prop::Eq(right.clone() + k.clone(), left.clone());
        let h = assume(nat_env(), body.clone())?;
        let le = le_intro(nat_env(), &right, &left, &k, &h)?; // ZLe(c, d, a, b, __k)
        let witness = exists_intro(nat_env(), &right_body, "k", &k, &le)?;
        let reached = or_intro_right(nat_env(), &goal_left, &witness)?;
        let opened = exists_elim(nat_env(), &assumed, "__k", &reached)?;
        imp_intro(nat_env(), &q, &opened)?
    };

    let split = or_elim(nat_env(), &total, &left_branch, &right_branch)?;
    let t = all_intro(nat_env(), "d", &split)?;
    let t = all_intro(nat_env(), "c", &t)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// The theorems of this module, in the order a reader wants them.
/// `forall a b c d k m. ZLe(a, b, c, d, k) -> ZLe(a*m, b*m, c*m, d*m, k*m)`:
/// scaling both sides by a natural keeps the order.
///
/// A natural is not negative, so multiplying an integer by one cannot turn the
/// order round. The premise's equation is multiplied by `m` on the right and
/// both sides are distributed: `((a+d)+k)*m` is `(a*m + d*m) + k*m` and
/// `(c+b)*m` is `c*m + b*m`, which is the claim. Three distribution steps and
/// one congruence, no normal form and no search.
pub fn z_le_scale(
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    k: &Term,
    m: &Term,
) -> Result<Thm, Error> {
    let premise = assume(nat_env(), zle(a, b, c, d, k))?;
    let h = le_elim(nat_env(), &premise)?; // (a + d) + k = c + b
    let (ad, km) = (a.clone() + d.clone(), k.clone() * m.clone());
    let left = peano::chain(&[
        peano::mul_distrib_right(m, &ad, k)?, // ((a+d)+k)*m = (a+d)*m + k*m
        add_congr(nat_env(), &peano::mul_distrib_right(m, a, d)?, &refl(nat_env(), &km)?)?, // = (a*m + d*m) + k*m
    ])?;
    let scaled = mul_congr(nat_env(), &h, &refl(nat_env(), m)?)?; // ((a+d)+k)*m = (c+b)*m
    let right = peano::mul_distrib_right(m, c, b)?; // (c+b)*m = c*m + b*m
    let goal = peano::chain(&[sym(nat_env(), &left)?, scaled, right])?;
    let le = le_intro(nat_env(), 
        &((a.clone() * m.clone()) + (d.clone() * m.clone())),
        &((c.clone() * m.clone()) + (b.clone() * m.clone())),
        &km,
        &goal,
    )?;
    let t = imp_intro(nat_env(), &zle(a, b, c, d, k), &le)?;
    let t = all_intro(nat_env(), "m", &t)?;
    let t = all_intro(nat_env(), "k", &t)?;
    let t = all_intro(nat_env(), "d", &t)?;
    let t = all_intro(nat_env(), "c", &t)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `forall a b c d e f k. ZLe(a, b, c, d, k) -> ZLe(a+e, b+f, c+e, d+f, k)`:
/// adding the same integer to both sides keeps the order.
///
/// The premise is `(a+d)+k = c+b`, and the claim's two sides are that equation
/// with `e+f` added and the summands regrouped: `(a+e)+(d+f)` is `(a+d)+(e+f)`
/// and `k` moves past it, and `(c+b)+(e+f)` is `(c+e)+(b+f)`. Both regroupings
/// are `swap_pairs` and two associativities, written out; nothing is normalised
/// by a search.
pub fn z_le_add(
    a: &Term,
    b: &Term,
    c: &Term,
    d: &Term,
    e: &Term,
    f: &Term,
    k: &Term,
) -> Result<Thm, Error> {
    // `(x+y) + (z+w) = (x+z) + (y+w)`: the two pairs exchange their second
    // members. Five steps - two associativities take the sum apart, `y` and `z`
    // swap under the first member, and the associativities put it back together.
    // A closure and not a `fn`: a named function that builds a `Thm` is a theorem
    // the index has to account for, and this one is a step inside this proof.
    let swap_pairs = |x: &Term, y: &Term, z: &Term, w: &Term| -> Result<Thm, Error> {
        let (zw, yw) = (z.clone() + w.clone(), y.clone() + w.clone());
        peano::chain(&[
            peano::add_assoc_at(x, y, &zw)?, // (x+y)+(z+w) = x+(y+(z+w))
            add_congr(nat_env(), &refl(nat_env(), x)?, &sym(nat_env(), &peano::add_assoc_at(y, z, w)?)?)?, // = x+((y+z)+w)
            add_congr(nat_env(), &refl(nat_env(), x)?, &add_congr(nat_env(), &peano::add_comm_at(y, z)?, &refl(nat_env(), w)?)?)?, // = x+((z+y)+w)
            add_congr(nat_env(), &refl(nat_env(), x)?, &peano::add_assoc_at(z, y, w)?)?, // = x+(z+(y+w))
            sym(nat_env(), &peano::add_assoc_at(x, z, &yw)?)?, // = (x+z)+(y+w)
        ])
    };
    let premise = assume(nat_env(), zle(a, b, c, d, k))?;
    let h = le_elim(nat_env(), &premise)?; // (a + d) + k = c + b
    let ef = e.clone() + f.clone();
    // ((a+e)+(d+f)) + k = ((a+d)+(e+f)) + k
    let regrouped = add_congr(nat_env(), &swap_pairs(a, e, d, f)?, &refl(nat_env(), k)?)?;
    // ((a+d)+(e+f)) + k = ((a+d)+k) + (e+f)
    let ad = a.clone() + d.clone();
    let past_k = peano::chain(&[
        peano::add_assoc_at(&ad, &ef, k)?, // = (a+d) + ((e+f)+k)
        add_congr(nat_env(), &refl(nat_env(), &ad)?, &peano::add_comm_at(&ef, k)?)?, // = (a+d) + (k+(e+f))
        sym(nat_env(), &peano::add_assoc_at(&ad, k, &ef)?)?, // = ((a+d)+k) + (e+f)
    ])?;
    let widened = add_congr(nat_env(), &h, &refl(nat_env(), &ef)?)?; // ((a+d)+k)+(e+f) = (c+b)+(e+f)
    let other = sym(nat_env(), &swap_pairs(c, e, b, f)?)?; // (c+b)+(e+f) = (c+e)+(b+f)
    let goal = peano::chain(&[regrouped, past_k, widened, other])?;
    let le = le_intro(nat_env(), 
        &((a.clone() + e.clone()) + (d.clone() + f.clone())),
        &((c.clone() + e.clone()) + (b.clone() + f.clone())),
        k,
        &goal,
    )?;
    let t = imp_intro(nat_env(), &zle(a, b, c, d, k), &le)?;
    let t = all_intro(nat_env(), "k", &t)?;
    let t = all_intro(nat_env(), "f", &t)?;
    let t = all_intro(nat_env(), "e", &t)?;
    let t = all_intro(nat_env(), "d", &t)?;
    let t = all_intro(nat_env(), "c", &t)?;
    let t = all_intro(nat_env(), "b", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about the integers' order";

pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let (a, b, c, d) = (
        Term::var("a"),
        Term::var("b"),
        Term::var("c"),
        Term::var("d"),
    );
    let (e, f) = (Term::var("e"), Term::var("f"));
    let (k, j, m) = (Term::var("k"), Term::var("j"), Term::var("m"));
    Ok(vec![
        // The one theorem in this tree whose proof is a file instead of a function.
        // `proofs/z_le_refl.script` states the goal and the three steps, and
        // `script::run` walks them with the same tactic functions `z_le_refl`
        // above calls - `le` is `le_intro`, `exact_law add_zero` is
        // `peano::add_zero_at` - so the theorem registered here is the same
        // theorem at the same cost: 10 records and 10 uses, the numbers the
        // catalogue pinned before the proof moved. The function above stays as
        // the hand-built route the script is measured against, and
        // `script::tests::the_migrated_theorem_costs_what_the_hand_built_proof_costs`
        // is the comparison.
        (
            "z_le_refl",
            crate::script::run_text(include_str!("../proofs/z_le_refl.script")).map_err(|_| {
                Error::Shape(
                    "z_le_refl: proofs/z_le_refl.script no longer proves the theorem this list \
                     registers; `cargo test -p burhan --lib script::` names the step that failed",
                )
            })?,
        ),
        ("z_le_antisym", z_le_antisym(&a, &b, &c, &d, &k, &j)?),
        ("z_le_trans", z_le_trans(&a, &b, &c, &d, &e, &f, &k, &j)?),
        ("z_le_scale", z_le_scale(&a, &b, &c, &d, &k, &m)?),
        ("z_le_add", z_le_add(&a, &b, &c, &d, &e, &f, &k)?),
        ("z_le_total", z_le_total()?),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vars() -> (Term, Term, Term, Term) {
        (
            Term::var("a"),
            Term::var("b"),
            Term::var("c"),
            Term::var("d"),
        )
    }

    /// The order is the kernel's `<=` between the two sums, so a statement about
    /// it is a `Prop` the kernel already has and not a second relation.
    #[test]
    fn the_order_is_the_kernels_less_or_equal_between_two_sums() {
        let (a, b, c, d) = vars();
        let k = Term::var("k");
        assert_eq!(
            zle(&a, &b, &c, &d, &k),
            Prop::Le(a.clone() + d.clone(), c.clone() + b.clone(), k.clone())
        );
    }

    /// The two premises of antisymmetry are discharged into the arrow, so the
    /// claim is closed and the pair equality is the body.
    #[test]
    fn antisymmetry_is_closed_and_concludes_the_pair_equality() {
        let (a, b, c, d) = vars();
        let t = z_le_antisym(&a, &b, &c, &d, &Term::var("k"), &Term::var("j")).expect("antisym");
        assert!(t.hyps().is_empty(), "the two inequalities are discharged");
        let mut current = t.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                Prop::Imp(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(other, Prop::ZEq(a, b, c, d));
                    break;
                }
            }
        }
    }

    #[test]
    fn a_negated_integer_at_most_zero_is_at_least_zero() {
        let (a, b, k) = (Term::var("za"), Term::var("zb"), Term::var("zk"));
        let t = z_le_neg(&a, &b, &k).expect("the negation builds");
        assert!(t.hyps().is_empty(), "the negation carries no hypothesis");
        println!("z_le_neg {}", crate::peano::show(t.concl()));
        println!("z_le_neg kernel_steps={}", t.steps());
    }

    /// Transitivity carries the two witnesses as one sum, and the statement says
    /// so: the witness of the conclusion is `k + j`.
    #[test]
    fn transitivity_adds_the_two_witnesses() {
        let (a, b, c, d) = vars();
        let (e, f) = (Term::var("e"), Term::var("f"));
        let (k, j) = (Term::var("k"), Term::var("j"));
        let t = z_le_trans(&a, &b, &c, &d, &e, &f, &k, &j).expect("trans");
        assert!(t.hyps().is_empty(), "both premises are discharged");
        let expected = zle(&a, &b, &e, &f, &(k + j));
        let mut current = t.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                Prop::Imp(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(other, expected);
                    break;
                }
            }
        }
        println!("z_le_trans kernel_steps={}", t.steps());
    }


    #[test]
    fn totality_is_a_closed_disjunction_of_the_two_orders() {
        let t = z_le_total().expect("total");
        assert!(t.hyps().is_empty(), "nothing is assumed");
        let (a, b, c, d) = vars();
        let left = Prop::Exists("k".to_string(), Box::new(zle(&a, &b, &c, &d, &Term::var("k"))));
        let right = Prop::Exists("k".to_string(), Box::new(zle(&c, &d, &a, &b, &Term::var("k"))));
        let mut current = t.concl().clone();
        loop {
            match current {
                Prop::All(_, next) => current = (*next).clone(),
                other => {
                    assert_eq!(other, Prop::Or(Box::new(left), Box::new(right)));
                    break;
                }
            }
        }
    }

}

/// `a = b + c  |-  ZLe(a, b, c, 0, 0) and ZLe(0, c, a, b, 2*c)`: the signed
/// difference is at most its distance, and the negation of the distance is at
/// most the difference.
///
/// This is the join the tree did not have. `subtract::abs_rel` and
/// `subtract::abs_exists` say what a distance is, on the naturals, and this
/// module is the signed order, and nothing connected the two: a caller that knows
/// `a - b = c` had no way to read it as `-c <= a - b <= c`.
///
/// The witness is fixed and not existential: a caller who knows which branch of
/// the distance it is on gets both bounds with the witnesses `0` and `2*c`, and
/// an `exists` here would cost an extraction at every use.
pub fn z_bounds_of_the_distance_left(
    a: &Term,
    b: &Term,
    c: &Term,
    h: &Thm,
) -> Result<Thm, Error> {
    let zero = Term::lit(0);
    let two_c = Term::lit(2) * c.clone();
    // `(a + 0) + 0 = c + b`, from `a = b + c`
    let s1 = peano::add_zero_at(&(a.clone() + zero.clone()))?;
    let s2 = peano::add_zero_at(a)?;
    let s3 = h.clone();
    let s4 = peano::add_comm_at(b, c)?;
    for (n, t) in [("s1", &s1), ("s2", &s2), ("s3", &s3), ("s4", &s4)] {
        println!("UPPER {} {}", n, crate::peano::show(t.concl()));
    }
    let upper_eq = peano::chain(&[s1, s2, s3, s4])?;
    let upper = le_intro(nat_env(), 
        &(a.clone() + zero.clone()),
        &(c.clone() + b.clone()),
        &zero,
        &upper_eq,
    )?;
    // `(0 + b) + 2*c = a + c`, from `a = b + c`
    let lower_eq = peano::chain(&[
        crate::t2::identity(
            &((zero.clone() + b.clone()) + two_c.clone()),
            &((b.clone() + c.clone()) + c.clone()),
        )?,
        sym(nat_env(), &add_congr(nat_env(), h, &refl(nat_env(), c)?)?)?,
    ])?;
    let lower = le_intro(nat_env(), 
        &(zero.clone() + b.clone()),
        &(a.clone() + c.clone()),
        &two_c,
        &lower_eq,
    )?;
    and_intro(nat_env(), &upper, &lower)
}

/// `b = a + c  |-  ZLe(a, b, c, 0, 2*c) and ZLe(0, c, a, b, 0)`: the same two
/// bounds on the other branch of the distance.
pub fn z_bounds_of_the_distance_right(
    a: &Term,
    b: &Term,
    c: &Term,
    h: &Thm,
) -> Result<Thm, Error> {
    let zero = Term::lit(0);
    let two_c = Term::lit(2) * c.clone();
    // `(a + 0) + 2*c = c + b`, from `b = a + c`
    let r1 = crate::t2::identity(
        &((a.clone() + zero.clone()) + two_c.clone()),
        &((a.clone() + c.clone()) + c.clone()),
    )?;
    let r2 = add_congr(nat_env(), &peano::add_comm_at(a, c)?, &refl(nat_env(), c)?)?;
    let r3 = peano::add_assoc_at(c, a, c)?;
    let r4 = add_congr(nat_env(), &refl(nat_env(), c)?, &sym(nat_env(), h)?)?;
    let upper_eq = peano::chain(&[r1, r2, r3, r4])?;
    let upper = le_intro(nat_env(), 
        &(a.clone() + zero.clone()),
        &(c.clone() + b.clone()),
        &two_c,
        &upper_eq,
    )?;
    // `(0 + b) + 0 = a + c`, from `b = a + c`
    let lower_eq = peano::chain(&[
        crate::t2::identity(&((zero.clone() + b.clone()) + zero.clone()), b)?,
        h.clone(),
    ])?;
    let lower = le_intro(nat_env(), 
        &(zero.clone() + b.clone()),
        &(a.clone() + c.clone()),
        &zero,
        &lower_eq,
    )?;
    and_intro(nat_env(), &upper, &lower)
}

#[cfg(test)]
mod measure_distance_bounds {
    use super::*;

    #[test]
    fn the_two_branches_of_the_distance() -> Result<(), Error> {
        let v = Term::var;
        let (a, b, c) = (v("a"), v("b"), v("c"));
        let hl = assume(nat_env(), crate::subtract::sub(&a, &b, &c))?;
        let t = z_bounds_of_the_distance_left(&a, &b, &c, &hl)?;
        println!(
            "BOUNDS_LEFT state={} steps={} occ={} hyps={}",
            t.derivation_state(),
            t.steps(),
            t.occurrences(),
            t.hyps().len()
        );
        let hr = assume(nat_env(), crate::subtract::sub(&b, &a, &c))?;
        let u = z_bounds_of_the_distance_right(&a, &b, &c, &hr)?;
        println!(
            "BOUNDS_RIGHT state={} steps={} occ={} hyps={}",
            u.derivation_state(),
            u.steps(),
            u.occurrences(),
            u.hyps().len()
        );
        println!("BOUNDS_RIGHT concl {}", crate::peano::show(u.concl()));
        Ok(())
    }
}

#[cfg(test)]
mod the_direction_of_associativity {
    use super::*;

    /// `add_assoc` and `add_assoc_at` both read `(x + y) + z = x + (y + z)`.
    ///
    /// Associativity is written in both directions in ordinary use, so the
    /// direction a rule takes is not something to assume: a chain written the
    /// other way fails at `trans` with "the middle terms differ", which does not
    /// say which step is wrong. This test is the answer, and it fails if either
    /// direction ever changes.
    #[test]
    fn both_read_left_to_right() -> Result<(), Error> {
        let v = Term::var;
        let (x, y, z) = (v("x"), v("y"), v("z"));
        let pointwise = peano::add_assoc_at(&x, &y, &z)?;
        let universal = all_elim(nat_env(), &peano::add_assoc()?, &x)?;
        let (m, k) = (v("m"), v("k"));
        for (name, t, a, b, c) in [
            ("add_assoc_at", pointwise, x.clone(), y, z),
            ("add_assoc", universal, x.clone(), m, k),
        ] {
            match t.concl() {
                Prop::Eq(left, right) => {
                    assert_eq!(*left, (a.clone() + b.clone()) + c.clone(), "{name} left side");
                    assert_eq!(*right, a.clone() + (b.clone() + c.clone()), "{name} right side");
                    println!("{name}: (({a:?} + {b:?}) + {c:?}) = ({a:?} + ({b:?} + {c:?}))");
                }
                _ => panic!("{name} is not an equation"),
            }
        }
        Ok(())
    }
}
