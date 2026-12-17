//! `<=` on the naturals, from its definition: `a <= b` when some `k` makes
//! `a + k = b`.
//!
//! Nothing here is assumed. Every theorem builds a witness and hands the kernel
//! the equation behind it, so the only rules involved are `le_intro`,
//! `le_elim` and the arithmetic in `peano`.

use crate::at;
use crate::kernel::{Error, Term, Prop, Thm};
use crate::recorder::*;
use crate::peano::*;

fn split(t: &Thm) -> Result<(Term, Term, Term), Error> {
    match t.concl() {
        Prop::Le(a, b, k) => Ok((a.clone(), b.clone(), k.clone())),
        _ => Err(Error::Shape("expected an inequality")),
    }
}

/// `a <= a`, witness zero.
pub fn le_refl(a: &Term) -> Result<Thm, Error> {
    let z = Term::lit(0);
    le_intro(nat_env(), a, a, &z, &all_elim(nat_env(), &add_zero()?, a)?)
}

/// `0 <= n`, witness `n`.
pub fn zero_le(n: &Term) -> Result<Thm, Error> {
    le_intro(nat_env(), &Term::lit(0), n, n, &zero_add_ax(n)?)
}

/// `Lit a <= Lit c` when it is true, witness `c - a`.
pub fn lit_le(a: u128, c: u128) -> Result<Thm, Error> {
    if a > c {
        return Err(Error::Numeral("lit_le: the left numeral is larger"));
    }
    let k = c - a;
    let eq = eval_lit(nat_env(), Op::Add, a, k)?;
    le_intro(nat_env(), &Term::lit(a), &Term::lit(c), &Term::lit(k), &eq)
}

/// `a = c  |-  a <= c`, witness zero.
/// The two terms of `a <= b`, read off a proposition.
///
/// The environment defines `le(a, b)` as `Exists("k", Eq(add(a, k), b))`, and
/// `Env::expand` unfolds a `Prop::Call` before any rule sees it, so a `Thm`
/// never carries the call: every reader of an inequality reads this shape. It is
/// written down once here rather than once per reader.
pub fn le_parts(p: &Prop) -> Option<(&Term, &Term)> {
    let Prop::Exists(_, body) = p else { return None };
    let Prop::Eq(left, right) = &**body else { return None };
    let Term::App(head, args) = left else { return None };
    let Term::Name(name) = &**head else { return None };
    if name != "add" || args.len() != 2 {
        return None;
    }
    Some((&args[0], right))
}

pub fn le_of_eq(t: &Thm) -> Result<Thm, Error> {
    let (a, c) = match t.concl() {
        Prop::Eq(a, c) => (a, c),
        _ => return Err(Error::Shape("le_of_eq needs an equation")),
    };
    let z = Term::lit(0);
    let step = chain(&[
        add_congr(nat_env(), t, &refl(nat_env(), &z)?)?,  // a + 0 = c + 0
        all_elim(nat_env(), &add_zero()?, c)?, // c + 0 = c
    ])?;
    le_intro(nat_env(), a, c, &z, &step)
}

/// `a <= b  |-  a + c <= b + c`, same witness.
pub fn add_le_right(t: &Thm, c: &Term) -> Result<Thm, Error> {
    let (a, b, k) = split(t)?;
    let step = chain(&[
        add_assoc_at(&a, c, &k)?,                     // (a + c) + k = a + (c + k)
        add_congr(nat_env(), &refl(nat_env(), &a)?, &add_comm_at(c, &k)?)?, // a + (c + k) = a + (k + c)
        sym(nat_env(), &add_assoc_at(&a, &k, c)?)?,              // a + (k + c) = (a + k) + c
        add_congr(nat_env(), &le_elim(nat_env(), t)?, &refl(nat_env(), c)?)?,          // (a + k) + c = b + c
    ])?;
    le_intro(nat_env(), 
        &(a.clone() + c.clone()),
        &(b.clone() + c.clone()),
        &k,
        &step,
    )
}

/// `a <= b  |-  c * a <= c * b`, witness `c * k`. Valid over the naturals
/// because `c * (a + k) = c*a + c*k`.
/// `a <= b` and `c <= d`  |-  `a + c <= b + d`, witness `k + j`. The two
/// bounds add, which is what a bound on each element needs before it can be
/// summed.
pub fn le_add(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, b, k) = split(t1)?;
    let (c, d, j) = split(t2)?;
    let step = chain(&[
        add_assoc_at(&a, &c, &(k.clone() + j.clone()))?, // (a+c)+(k+j) = a+(c+(k+j))
        add_congr(nat_env(), &refl(nat_env(), &a)?, &sym(nat_env(), &add_assoc_at(&c, &k, &j)?)?)?, // a+(c+(k+j)) = a+((c+k)+j)
        add_congr(nat_env(), &refl(nat_env(), &a)?, &add_congr(nat_env(), &add_comm_at(&c, &k)?, &refl(nat_env(), &j)?)?)?, // a+((c+k)+j) = a+((k+c)+j)
        add_congr(nat_env(), &refl(nat_env(), &a)?, &add_assoc_at(&k, &c, &j)?)?, // a+((k+c)+j) = a+(k+(c+j))
        sym(nat_env(), &add_assoc_at(&a, &k, &(c.clone() + j.clone()))?)?, // a+(k+(c+j)) = (a+k)+(c+j)
        add_congr(nat_env(), &le_elim(nat_env(), t1)?, &le_elim(nat_env(), t2)?)?,           // (a+k)+(c+j) = b+d
    ])?;
    le_intro(nat_env(), &(a + c), &(b + d), &(k + j), &step)
}

pub fn mul_le_left(t: &Thm, c: &Term) -> Result<Thm, Error> {
    let (a, b, k) = split(t)?;
    let ck = c.clone() * k.clone();
    let step = chain(&[
        sym(nat_env(), &distrib_at(c, &a, &k)?)?,       // c*a + c*k = c * (a + k)
        mul_congr(nat_env(), &refl(nat_env(), c)?, &le_elim(nat_env(), t)?)?, // c * (a + k) = c * b
    ])?;
    le_intro(nat_env(), 
        &(c.clone() * a.clone()),
        &(c.clone() * b.clone()),
        &ck,
        &step,
    )
}

/// `a <= b` and `b = b'`  |-  `a <= b'`, same witness.
pub fn le_congr_right(t: &Thm, eq: &Thm) -> Result<Thm, Error> {
    let (a, _, k) = split(t)?;
    let step = chain(&[le_elim(nat_env(), t)?, eq.clone()])?;
    let b2 = match eq.concl() {
        Prop::Eq(_, c) => c.clone(),
        _ => return Err(Error::Shape("le_congr_right needs an equation")),
    };
    le_intro(nat_env(), &a, &b2, &k, &step)
}

/// `a' = a` and `a <= b`  |-  `a' <= b`, same witness.
///
/// The equation is oriented with the side being introduced first: the chain runs
/// `a' + k = a + k` into `a + k = b`, so the equation's right side has to be the
/// inequality's left side. Every caller hands in `sym(...)` of the equation it
/// holds for that reason, and an equation the other way round fails with `trans:
/// the middle terms differ` rather than building a statement about nothing.
pub fn le_congr_left(eq: &Thm, t: &Thm) -> Result<Thm, Error> {
    let (a, b, k) = split(t)?;
    let a2 = match eq.concl() {
        Prop::Eq(l, _) => l.clone(),
        _ => return Err(Error::Shape("le_congr_left needs an equation")),
    };
    let step = chain(&[
        add_congr(nat_env(), eq, &refl(nat_env(), &k)?)?, // a' + k = a + k
        le_elim(nat_env(), t)?,                // a + k = b
    ])?;
    let _ = a;
    le_intro(nat_env(), &a2, &b, &k, &step)
}

/// `a <= b` and `b <= c`  |-  `a <= c`, witnesses added.
pub fn le_trans(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, _, k1) = split(t1)?;
    let (_, c, k2) = split(t2)?;
    let sum = k1.clone() + k2.clone();
    let step = chain(&[
        sym(nat_env(), &add_assoc_at(&a, &k1, &k2)?)?, // a + (k1 + k2) = (a + k1) + k2
        add_congr(nat_env(), &le_elim(nat_env(), t1)?, &refl(nat_env(), &k2)?)?, // (a + k1) + k2 = b + k2
        le_elim(nat_env(), t2)?,                       // b + k2 = c
    ])?;
    le_intro(nat_env(), &a, &c, &sum, &step)
}

/// `a <= b` and `b <= a`  |-  `a = b`, the two inequalities handed in.
///
/// The closed form of the same claim is `le_antisym`, which takes nothing and
/// states the two implications itself; this is the form a caller uses when it
/// already holds both `Le` theorems.
///
/// Both witnesses are in hand, so nothing is chosen: `a + k = b` and
/// `b + j = a` give `(a + k) + j = a`, and `add_assoc` turns the left side into
/// `a + (k + j)`. That is `a + 0`, so `add_cancel` gives `k + j = 0`, and
/// `zero_sum` says a sum is zero only when both are. With `k = 0` the first
/// equation reads `a + 0 = b`.
pub fn le_antisym_of(t1: &Thm, t2: &Thm) -> Result<Thm, Error> {
    let (a, b, k) = split(t1)?;
    let (b_again, a_again, j) = split(t2)?;
    if a != a_again || b != b_again {
        return Err(Error::Mismatch(
            "le_antisym_of: the two inequalities are not a <= b and b <= a",
        ));
    }
    let zero = Term::lit(0);
    let e1 = le_elim(nat_env(), t1)?; // a + k = b
    let e2 = le_elim(nat_env(), t2)?; // b + j = a

    let down = chain(&[
        add_congr(nat_env(), &e1, &refl(nat_env(), &j)?)?, // (a+k) + j = b + j
        e2,                          // b + j = a
    ])?; // (a+k) + j = a
    let sum_is_a = chain(&[sym(nat_env(), &add_assoc_at(&a, &k, &j)?)?, down])?; // a + (k+j) = a

    // `add_cancel` cancels the term on the right, so both sides move the sum
    // behind the added term before it can be used.
    let kj = k.clone() + j.clone();
    let on_the_right = chain(&[
        sym(nat_env(), &add_comm_at(&a, &kj)?)?, // (k+j) + a = a + (k+j)
        sum_is_a,                     // a + (k+j) = a
        sym(nat_env(), &add_zero_at(&a)?)?,      // a = a + 0
        add_comm_at(&a, &zero)?,      // a + 0 = 0 + a
    ])?; // (k+j) + a = 0 + a
    let kj_is_zero = imp_elim(nat_env(), &add_cancel_at(&kj, &zero, &a)?, &on_the_right)?; // k+j = 0
    let k_is_zero = imp_elim(nat_env(), &zero_sum_at(&k, &j)?, &kj_is_zero)?; // k = 0

    let with_zero = add_congr(nat_env(), &refl(nat_env(), &a)?, &k_is_zero)?; // a+k = a+0
    let a_plus_zero = chain(&[sym(nat_env(), &with_zero)?, e1])?; // a+0 = a+k = b
    chain(&[sym(nat_env(), &add_zero_at(&a)?)?, a_plus_zero]) // a = a+0 = b
}

/// The theorems about `<=`, in the order a reader wants them.
/// `a + c <= b + c  |-  a <= b`: the same term can be cancelled on the right.
///
/// The hypothesis says `(a+c) + j = b + c` for some `j`, and the conclusion is
/// `a <= b` with the same `j`. Getting there is `+`'s own laws and nothing else:
/// `(a+c) + j` is `(a+j) + c`, so the hypothesis is `(a+j) + c = b + c`, and
/// `add_cancel_at` drops the `c` from both sides.
pub fn le_cancel_right(a: &Term, b: &Term, c: &Term, j: &Term) -> Result<Thm, Error> {
    let hyp = Prop::Le(a.clone() + c.clone(), b.clone() + c.clone(), j.clone());
    let h = assume(nat_env(), hyp.clone())?;
    let with_j = le_elim(nat_env(), &h)?; // (a+c) + j = b + c
    let to_c = chain(&[
        add_assoc_at(a, c, j)?,                     // (a+c)+j = a+(c+j)
        add_congr(nat_env(), &refl(nat_env(), a)?, &add_comm_at(c, j)?)?, //         = a+(j+c)
        sym(nat_env(), &add_assoc_at(a, j, c)?)?,              //         = (a+j)+c
    ])?;
    let with_c = trans(nat_env(), &sym(nat_env(), &to_c)?, &with_j)?; // (a+j) + c = b + c
    let cancel = add_cancel_at(&(a.clone() + j.clone()), b, c)?;
    let eq = imp_elim(nat_env(), &cancel, &with_c)?; // a + j = b
    let le = le_intro(nat_env(), a, b, j, &eq)?;
    imp_intro(nat_env(), &hyp, &le)
}

/// `a * S(m) <= b * S(m)  |-  exists j. a + j = b`: a positive factor cancels.
///
/// The multiplicative form of `le_cancel_right`, and it is totality that pays for
/// it rather than arithmetic. If `a <= b` the disjunct is the goal. If `b <= a`,
/// multiplying by `S(m)` turns that disjunct into `b*S(m) <= a*S(m)`, which meets
/// the hypothesis in `le_antisym_of`, and `peano::mul_cancel` reads the resulting
/// equation as `a = b`. The witness is a parameter for the same reason
/// `le_cancel_right` takes one: the caller holds an inequality at a witness it
/// built, and the implication only meets it if the antecedent is that statement.
///
/// `total::le_total` is 170 steps in `total.rs` and this is
/// the proof it exists for: without it the same statement needs an induction on
/// the slack, because the sum in `a*S(m) + k = b*S(m)` blocks `mul_cancel`.
pub fn le_mul_cancel_right(
    a: &Term,
    b: &Term,
    m: &Term,
    slack: &Term,
) -> Result<Thm, Error> {
    let sm = Term::Succ(Box::new(m.clone()));
    let hyp = Prop::Le(a.clone() * sm.clone(), b.clone() * sm.clone(), slack.clone());
    let h = assume(nat_env(), hyp.clone())?;

    let goal_body = Prop::Eq(a.clone() + Term::var("k"), b.clone());
    let goal = Prop::Exists("k".to_string(), Box::new(goal_body.clone()));
    let tot = all_elim(nat_env(), &all_elim(nat_env(), &crate::total::le_total()?, a)?, b)?;

    // a <= b: the disjunct is the goal.
    let left = {
        let h = assume(nat_env(), goal.clone())?;
        imp_intro(nat_env(), &goal, &h)?
    };

    // b <= a: multiply by S(m), meet the hypothesis, cancel the factor.
    let right = {
        let disjunct = Prop::Exists(
            "k".to_string(),
            Box::new(Prop::Eq(b.clone() + Term::var("k"), a.clone())),
        );
        let w = Term::var("__w");
        crate::under!(disjunct, |ex| {
        crate::open!(ex, "__w", |hsum| {
        let le_ba = le_intro(nat_env(), b, a, &w, &hsum)?; // b <= a
        let scaled = mul_le_left(&le_ba, &sm)?; // S(m)*b <= S(m)*a
        let moved_left = le_congr_left(&crate::peano::mul_comm_at(b, &sm)?, &scaled)?; // b*S(m) <= S(m)*a
        let moved = le_congr_right(&moved_left, &crate::peano::mul_comm_at(&sm, a)?)?; // b*S(m) <= a*S(m)
        let same = le_antisym_of(&h, &moved)?; // a*S(m) = b*S(m)
        let cancel = crate::at!(crate::peano::mul_cancel()?, a, b, m)?;
        let eq = imp_elim(nat_env(), &cancel, &same)?; // a = b
        let le = le_of_eq(&eq)?; // a + 0 = b
        exists_intro(nat_env(), &goal_body, "k", &Term::lit(0), &le_elim(nat_env(), &le)?)
        })
        })?
    };

    let result = or_elim(nat_env(), &tot, &left, &right)?;
    imp_intro(nat_env(), &hyp, &result)
}

/// The heading `peano::report` prints this module under.
pub const LABEL: &str = "derived about <=";

pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    let (x, y, z) = (Term::var("x"), Term::var("y"), Term::var("z"));
    let (k1, k2) = (Term::var("k1"), Term::var("k2"));
    let h1 = assume(nat_env(), Prop::Le(x.clone(), y.clone(), k1))?;
    let h2 = assume(nat_env(), Prop::Le(y.clone(), z.clone(), k2))?;
    let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
    let ky = Term::var("ky");
    let eq_ab = assume(nat_env(), Prop::Eq(a.clone(), b.clone()))?;
    let eq_ba = assume(nat_env(), Prop::Eq(b.clone(), a.clone()))?;
    let eq_bc = assume(nat_env(), Prop::Eq(b.clone(), c.clone()))?;
    let le_ay = assume(nat_env(), Prop::Le(a.clone(), y.clone(), ky.clone()))?;
    let le_ab = assume(nat_env(), Prop::Le(a.clone(), b.clone(), ky.clone()))?;
    Ok(vec![
        ("lt_irrefl", lt_irrefl()?),
        ("lt_trans", lt_trans()?),
        ("lt_of_le_of_ne", lt_of_le_of_ne()?),
        ("le_refl", le_refl(&x)?),
        ("zero_le", zero_le(&y)?),
        ("lit_le", lit_le(7, 9)?),
        // The three rewriting lemmas, each built where it says something. At a
        // reflexive instance `le_of_eq` prints `x <= x`, which is `le_refl` again,
        // and the two combinators print an inequality under a hypothesis that
        // says it is itself. At the instantiations below each row reads as the
        // rewrite it is: an equation in, the same statement rewritten out.
        ("le_of_eq", le_of_eq(&eq_ab)?),
        ("le_congr_left", le_congr_left(&eq_ba, &le_ay)?),
        ("le_congr_right", le_congr_right(&le_ab, &eq_bc)?),
        ("add_le_right", add_le_right(&h1, &Term::lit(1))?),
        ("mul_le_left", mul_le_left(&h1, &Term::lit(2))?),
        ("le_trans", le_trans(&h1, &h2)?),
        // rewriting the left side of an inequality: a cell claims it proved, and
        // no report rebuilt it until the coverage gate looked for it
        (
            "le_cancel_right",
            le_cancel_right(&x, &y, &z, &Term::var("k1"))?,
        ),
        (
            "le_mul_cancel_right",
            le_mul_cancel_right(&x, &y, &z, &Term::var("k2"))?,
        ),
        ("le_antisym", le_antisym()?),
        (
            "le_antisym_at",
            le_antisym_at(&Term::lit(1), &Term::lit(1), &Term::lit(0), &Term::lit(0))?,
        ),
        (
            "le_antisym_of",
            le_antisym_of(
                &h1,
                &assume(nat_env(), Prop::Le(y.clone(), x.clone(), Term::var("k1")))?,
            )?,
        ),
    ])
}

// The declarations below use this: the import sits with them so that adding
// a cell moves no theorem down a line.
use crate::cells::{cell, test, theorem};
use crate::recorder::nat_env;

// ---------------------------------------------------------------------------
// The cells of the `le` row: this is the module that defines `<=`.
//
// One `cell!` per column, in the order the matrix prints them. A pull request
// that proves something about `le` edits this block and no other file, which
// is the point: the matrix was one tsv that every theorem pull request edited.
// `cargo xtask matrix --check` refuses a cell declared twice, a malformed one,
// and one the generated page does not carry.
// ---------------------------------------------------------------------------

cell! {
    row: "le",
    column: "commutative",
    state: "refuted",
    evidence: [test("crates/burhan/tests/refutations.rs::le_is_not_commutative")],
    risk: "-",
    shape: "-",
    note: "false: 0 <= 1 holds by lit_le (order.rs:32) and 1 <= 0 is refused; refutations.rs asserts the refusal",
}

cell! {
    row: "le",
    column: "associative",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "`<=` is a relation, not an operation: there is nothing to associate",
}

cell! {
    row: "le",
    column: "distributive-left",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "le",
    column: "distributive-right",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "a relation does not distribute over an operation",
}

cell! {
    row: "le",
    column: "identity",
    state: "proved",
    evidence: [theorem("le_refl", "order.rs", 21, "a633e52830ff63c2"), theorem("zero_le", "order.rs", 27, "9d7fa65acecf5a9d")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "cancellation",
    state: "proved",
    evidence: [theorem("le_cancel_right", "order.rs", 204, "7e8f40f3e2d1343f"), test("crates/burhan/tests/proofs.rs::a_term_cancels_on_the_right_of_an_inequality")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "monotone",
    state: "proved",
    evidence: [theorem("le_trans", "order.rs", 139, "70fac73972266d89")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "total",
    state: "proved",
    evidence: [theorem("le_total", "total.rs", 207, "9e98d6732d4d19e2"), test("crates/burhan/tests/total.rs::every_two_naturals_are_comparable")],
    risk: "-",
    shape: "-",
    note: "-",
}

cell! {
    row: "le",
    column: "distinct",
    state: "proved",
    evidence: [theorem("le_antisym", "order.rs", 474, "607b077e77485c12"), test("crates/burhan/src/order.rs::two_numbers_each_at_most_the_other_are_the_same")],
    risk: "-",
    shape: "-",
    note: "two numbers each at most the other are equal: `add_cancel_at` on `(k + j) + a = 0 + a` gives `k + j = 0`, and `peano::zero_sum_all` gives `k = 0`. That theorem is still `pending` in this matrix: the cell is proved and it leans on one theorem with no cell, named here rather than smoothed over",
}

cell! {
    row: "le",
    column: "injective",
    state: "not-a-shape",
    evidence: [],
    risk: "-",
    shape: "operation",
    note: "injectivity is a property of a function; `Le(a, b, k)` is a relation with a witness",
}

cell! {
    row: "le",
    column: "transport",
    state: "proved",
    evidence: [theorem("le_congr_left", "order.rs", 124, "a36be31478f134fb"), theorem("le_congr_right", "order.rs", 107, "4f2425d2bff2241f")],
    risk: "-",
    shape: "-",
    note: "-",
}

/// `Le(a, b, k)` and `Le(b, a, j)` give `a = b`: two numbers that are each at
/// most the other are the same number.
///
/// The two witnesses give `a + k = b` and `b + j = a`, so `(a + k) + j = a`,
/// which associativity turns into `a + (k + j) = a`. That equation and `a + 0 =
/// a` say `(k + j) + a = 0 + a`, and cancellation drops the `a`: `k + j = 0`.
/// A sum that is zero leaves nothing on either side, so `k = 0`, and `a + k = b`
/// with `k = 0` is `a = b`.
///
/// The binders are `__`-prefixed for the reason `pow_add_all` states: a caller
/// whose term is named `k` cannot be handed a theorem whose binder is also `k`,
/// because the substitution refuses the capture rather than renaming.
///
/// The last step is `peano::zero_sum_all`, which the matrix still lists as
/// `pending`: this theorem is proved, and it leans on one theorem that has no
/// cell yet. That is written down here rather than smoothed over.
pub fn le_antisym() -> Result<Thm, Error> {
    let (a, b) = (Term::var("__a"), Term::var("__b"));
    let (k, j) = (Term::var("__k"), Term::var("__j"));
    let zero = Term::lit(0);

    let hk = assume(nat_env(), Prop::Le(a.clone(), b.clone(), k.clone()))?;
    let hj = assume(nat_env(), Prop::Le(b.clone(), a.clone(), j.clone()))?;
    let ab = le_elim(nat_env(), &hk)?; // a + k = b
    let ba = le_elim(nat_env(), &hj)?; // b + j = a

    let sum = k.clone() + j.clone();
    let widened = add_congr(nat_env(), &ab, &refl(nat_env(), &j)?)?; // (a + k) + j = b + j
    let to_a = chain(&[widened, ba])?; // (a + k) + j = a
    let assoc = add_assoc_at(&a, &k, &j)?; // (a + k) + j = a + (k + j)
    let left = chain(&[sym(nat_env(), &assoc)?, to_a])?; // a + (k + j) = a
    let zero_a = zero_add_ax(&a)?; // 0 + a = a
    let same = chain(&[add_comm_at(&sum, &a)?, left, sym(nat_env(), &zero_a)?])?; // (k + j) + a = 0 + a
    let kj_zero = imp_elim(nat_env(), &add_cancel_at(&sum, &zero, &a)?, &same)?; // k + j = 0

    let k_zero = imp_elim(nat_env(), &all_elim(nat_env(), &all_elim(nat_env(), &zero_sum_all()?, &j)?, &k)?, &kj_zero)?; // k = 0

    let congr = add_congr(nat_env(), &refl(nat_env(), &a)?, &k_zero)?; // a + k = a + 0
    let a_zero_is_b = chain(&[sym(nat_env(), &congr)?, ab])?; // a + 0 = b
    let a_is_b = chain(&[sym(nat_env(), &add_zero_at(&a)?)?, a_zero_is_b])?; // a = b

    let t = imp_intro(nat_env(), &Prop::Le(b.clone(), a.clone(), j.clone()), &a_is_b)?;
    let t = imp_intro(nat_env(), &Prop::Le(a.clone(), b.clone(), k.clone()), &t)?;
    // The four binders in one call: `close!` is `all_intro` repeated, in the
    // order written, so the derivation is the same four records.
    crate::close!(t, "__a", "__b", "__k", "__j")
}

/// `lt(a, b, k)` is `a < b`: `S(a) + k = b`.
///
/// The same proposition the tree wrote by hand as `Prop::Le(Succ(a), b, k)` -
/// `eisenstein::three_lt_four` at `eisenstein.rs:653` is one place - with a name.
pub fn lt(a: &Term, b: &Term, k: &Term) -> Prop {
    Prop::Le(Term::Succ(Box::new(a.clone())), b.clone(), k.clone())
}

/// `forall a k. S(a) + k = a -> False`: nothing is smaller than itself.
///
/// `S(a) + k` is `S(a + k)`, which is `a + S(k)`, and `no_self_successor` says a
/// positive step changes the number.
pub fn lt_irrefl() -> Result<Thm, Error> {
    let (a, k) = (Term::var("a"), Term::var("k"));
    let hyp = lt(&a, &a, &k);
    let h = assume(nat_env(), hyp.clone())?;
    let same = chain(&[
        crate::peano::add_succ_at(&a, &k)?,          // a + S(k) = S(a + k)
        sym(nat_env(), &crate::kernel::succ_add_ax(&a, &k)?)?, // S(a + k) = S(a) + k
        crate::kernel::le_elim(&h)?,          //            = a
    ])?;
    let absurd = imp_elim(nat_env(), &at!(crate::peano::no_self_successor()?, &a, &k)?, &same)?;
    let t = imp_intro(nat_env(), &hyp, &absurd)?;
    let t = all_intro(nat_env(), "k", &t)?;
    all_intro(nat_env(), "a", &t)
}

/// `forall a b c j k. a < b -> b < c -> S(a) + (S(j) + k) = c`.
///
/// The witness for `a < c` is `S(j) + k`: `S(a) + j = b` makes `S(b)` the same as
/// `S(a) + S(j)`, and the second hypothesis adds `k` on the right.
pub fn lt_trans() -> Result<Thm, Error> {
    let (a, b, c) = (Term::var("a"), Term::var("b"), Term::var("c"));
    let (j, k) = (Term::var("j"), Term::var("k"));
    let sa = Term::Succ(Box::new(a.clone()));
    let sj = Term::Succ(Box::new(j.clone()));
    let h1 = assume(nat_env(), lt(&a, &b, &j))?;
    let h2 = assume(nat_env(), lt(&b, &c, &k))?;
    let same = chain(&[
        sym(nat_env(), &add_assoc_at(&sa, &sj, &k)?)?,             // Sa + (Sj + k) = (Sa + Sj) + k
        add_congr(nat_env(), &add_succ_at(&sa, &j)?, &refl(nat_env(), &k)?)?, // Sa + Sj = S(Sa + j)
        add_congr(nat_env(), &crate::kernel::succ_congr(&crate::kernel::le_elim(&h1)?)?, &refl(nat_env(), &k)?)?, // S(Sa + j) = S(b)
        crate::kernel::le_elim(&h2)?,                   // S(b) + k = c
    ])?;
    // The equation is the content; `Le` is the same statement with the witness named.
    let same = crate::kernel::le_intro(&sa, &c, &(sj.clone() + k.clone()), &same)?;
    let t = imp_intro(nat_env(), &lt(&b, &c, &k), &same)?;
    let t = imp_intro(nat_env(), &lt(&a, &b, &j), &t)?;
    crate::close!(t, "a", "b", "c", "j", "k")
}

/// `forall a b j. a <= b -> (a = b -> False) -> exists m. S(a) + m = b`:
/// at most and not equal is smaller.
///
/// `a + j = b` splits on `j`. At zero, `a + 0 = b` makes `a = b`, which the
/// second hypothesis refuses. At `S(j')`, `a + S(j')` is `S(a + j')`, which is
/// `S(a) + j'`, so `j'` is the witness.
pub fn lt_of_le_of_ne() -> Result<Thm, Error> {
    let (a, b, j) = (Term::var("a"), Term::var("b"), Term::var("n"));
    let sa = Term::Succ(Box::new(a.clone()));
    let body = lt(&a, &b, &Term::var("m"));
    let goal = Prop::Exists("m".to_string(), Box::new(body.clone()));
    let ne_prop = Prop::Imp(
        Box::new(Prop::Eq(a.clone(), b.clone())),
        Box::new(Prop::False),
    );
    let le_prop = Prop::Le(a.clone(), b.clone(), j.clone());
    let le_hyp = assume(nat_env(), le_prop.clone())?;
    let ne_hyp = assume(nat_env(), ne_prop.clone())?;
    let eq = crate::kernel::le_elim(&le_hyp)?; // a + j = b

    // j = 0: `a + 0 = b` is `a = b`, which the second hypothesis refuses.
    let at_zero = {
        let j_zero = assume(nat_env(), Prop::Eq(j.clone(), Term::lit(0)))?;
        let a_is_b = chain(&[
            sym(nat_env(), &add_zero_at(&a)?)?,                // a = a + 0
            add_congr(nat_env(), &refl(nat_env(), &a)?, &sym(nat_env(), &j_zero)?)?, // a + 0 = a + j
            eq.clone(),                             // a + j = b
        ])?;
        let absurd = imp_elim(nat_env(), &ne_hyp, &a_is_b)?;
        imp_intro(nat_env(), 
            &Prop::Eq(j.clone(), Term::lit(0)),
            &crate::kernel::false_elim(&absurd, &goal)?,
        )?
    };

    // j = S(j'): `S(a) + j'` is `S(a + j')`, which is `a + S(j')`, which is `b`.
    let at_succ = {
        let ex_prop = Prop::Exists(
            "j".to_string(),
            Box::new(Prop::Eq(
                j.clone(),
                Term::Succ(Box::new(Term::var("j"))),
            )),
        );
        let ex = assume(nat_env(), ex_prop.clone())?;
        let jp = Term::var("j1");
        let sjp = Term::Succ(Box::new(jp.clone()));
        let j_is = assume(nat_env(), Prop::Eq(j.clone(), sjp.clone()))?;
        let a_sjp = chain(&[
            add_congr(nat_env(), &refl(nat_env(), &a)?, &sym(nat_env(), &j_is)?)?, // a + S(j') = a + j
            eq.clone(),                            // a + j = b
        ])?;
        let s_ajp = chain(&[
            crate::kernel::succ_add_ax(&a, &jp)?,        // S(a) + j' = S(a + j')
            sym(nat_env(), &crate::peano::add_succ_at(&a, &jp)?)?,  // S(a + j') = a + S(j')
            a_sjp,                                        // = b
        ])?;
        let as_le = crate::kernel::le_intro(&sa, &b, &jp, &s_ajp)?;
        let proved = crate::kernel::exists_intro(&body, "m", &jp, &as_le)?;
        // `exists_elim` discharges the assumption itself, so the branch carries it
        // rather than introducing an arrow.
        let elim = crate::kernel::exists_elim(&ex, "j1", &proved)?;
        imp_intro(nat_env(), &ex_prop, &elim)?
    };

    let split = at!(crate::total::zero_or_succ_all()?, &j)?;
    let proven = crate::kernel::or_elim(&split, &at_zero, &at_succ)?;
    let t = imp_intro(nat_env(), &ne_prop, &proven)?;
    let t = imp_intro(nat_env(), &le_prop, &t)?;
    crate::close!(t, "a", "b", "n")
}

/// `Le(a, b, k)` and `Le(b, a, j)` at the terms the caller has.
pub fn le_antisym_at(a: &Term, b: &Term, k: &Term, j: &Term) -> Result<Thm, Error> {
    at!(le_antisym()?, a, b, k, j)
}

#[cfg(test)]
mod antisym_tests {
    use super::*;

    /// Two numbers each at most the other are the same number, and the claim
    /// comes out closed: no hypothesis survives, so the two `Le`s are
    /// discharged.
    #[test]
    fn two_bounds_add() {
        let env = crate::data::Env::new();
        let [a, b, c, d, k, j] = ["a", "b", "c", "d", "k", "j"].map(Term::var);
        let one = assume(nat_env(), Prop::Le(a.clone(), b.clone(), k.clone())).unwrap();
        let two = assume(nat_env(), Prop::Le(c.clone(), d.clone(), j.clone())).unwrap();
        let t = le_add(&one, &two).unwrap();
        assert_eq!(t.concl(), &Prop::Le(a + c, b + d, k + j),);
        assert_eq!(t.hyps().len(), 2);
        let _ = env;
        println!("two bounds add kernel_steps={}", t.steps());
    }

    #[test]
    fn two_numbers_each_at_most_the_other_are_the_same() -> Result<(), Error> {
        let (a, b) = (Term::var("a"), Term::var("b"));
        let (k, j) = (Term::var("k"), Term::var("j"));
        let t = le_antisym_at(&a, &b, &k, &j)?;
        assert_eq!(t.hyps().len(), 0, "both inequalities are discharged");
        match t.concl() {
            Prop::Imp(_, inner) => match &**inner {
                Prop::Imp(_, body) => assert_eq!(**body, Prop::Eq(a.clone(), b.clone())),
                other => panic!("the second premise is not an implication: {other:?}"),
            },
            other => panic!("the claim is not an implication: {other:?}"),
        }
        println!("{}", t.measure_line());
        Ok(())
    }
}

#[cfg(test)]
mod script_probe {
    use super::*;

    /// `le_refl`, the floor: one `all_elim`, and `at!` is the whole script.
    #[test]
    fn le_refl_as_a_script() -> Result<(), Error> {
        let a = Term::var("a");
        let hand = super::le_refl(&a).expect("hand");
        let z = Term::lit(0);
        let script = le_intro(nat_env(), &a, &a, &z, &crate::at!(super::add_zero()?, &a).expect("at")).expect("le_intro");
        crate::tactics::report_probe("le_refl", &hand, &script);
        Ok(())
    }
}

#[cfg(test)]
mod lt_tests {
    use super::*;

    #[test]
    fn lt_irrefl_is_measured() {
        let t = lt_irrefl().expect("the law");
        println!("{}", t.measure_line());
    }

    #[test]
    fn lt_trans_is_measured() {
        let t = lt_trans().expect("the law");
        println!("{}", t.measure_line());
    }

    #[test]
    fn lt_of_le_of_ne_is_measured() {
        let t = lt_of_le_of_ne().expect("the law");
        println!("{}", t.measure_line());
    }

    #[test]
    fn the_three_laws_as_they_print() {
        for (name, t) in [
            ("lt_irrefl", lt_irrefl().expect("the law")),
            ("lt_trans", lt_trans().expect("the law")),
            ("lt_of_le_of_ne", lt_of_le_of_ne().expect("the law")),
        ] {
            println!("{name} :: {}", show(t.concl()));
        }
    }

    #[test]
    fn lt_is_the_shape_the_tree_wrote_by_hand() {
        let (a, b, k) = (Term::var("a"), Term::var("b"), Term::var("k"));
        assert_eq!(
            lt(&a, &b, &k),
            Prop::Le(Term::Succ(Box::new(a.clone())), b.clone(), k.clone()),
            "the same proposition `eisenstein::three_lt_four` writes at eisenstein.rs:653"
        );
    }

    #[test]
    fn nothing_is_below_itself() -> Result<(), Error> {
        let (three, zero) = (Term::lit(3), Term::lit(0));
        let hyp = assume(nat_env(), lt(&three, &three, &zero))?;
        let t = imp_elim(nat_env(), &at!(lt_irrefl()?, &three, &zero)?, &hyp)?;
        assert_eq!(t.concl(), &Prop::False);
        println!("lt_irrefl at 3: steps={}", t.steps());
        Ok(())
    }

    #[test]
    fn at_most_and_not_equal_is_smaller() -> Result<(), Error> {
        let (two, five, three) = (Term::lit(2), Term::lit(5), Term::lit(3));
        let le = assume(nat_env(), Prop::Le(two.clone(), five.clone(), three.clone()))?;
        let ne = assume(nat_env(), Prop::Imp(
            Box::new(Prop::Eq(two.clone(), five.clone())),
            Box::new(Prop::False),
        ))?;
        let law = at!(lt_of_le_of_ne()?, &two, &five, &three)?;
        let t = imp_elim(nat_env(), &imp_elim(nat_env(), &law, &le)?, &ne)?;
        assert_eq!(
            t.concl(),
            &Prop::Exists("m".to_string(), Box::new(lt(&two, &five, &Term::var("m")))),
            "2 <= 5 and 2 != 5 leaves a witness for 2 < 5"
        );
        println!("lt_of_le_of_ne at 2 <= 5: steps={} :: {}", t.steps(), show(t.concl()));
        Ok(())
    }

    #[test]
    fn a_chain_of_two_small_steps() -> Result<(), Error> {
        let (one, two, three) = (Term::lit(1), Term::lit(2), Term::lit(3));
        let z = Term::lit(0);
        let h1 = assume(nat_env(), lt(&one, &two, &z))?;
        let h2 = assume(nat_env(), lt(&two, &three, &z))?;
        let law = at!(lt_trans()?, &one, &two, &three, &z, &z)?;
        let t = imp_elim(nat_env(), &imp_elim(nat_env(), &law, &h1)?, &h2)?;
        let witness = Term::Succ(Box::new(z.clone())) + z.clone();
        assert_eq!(t.concl(), &lt(&one, &three, &witness));
        println!("lt_trans 1 < 2 < 3: steps={}", t.steps());
        Ok(())
    }
}
