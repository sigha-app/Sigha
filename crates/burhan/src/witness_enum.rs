//! The witness, enumerated: a term built out of the goal's own variables, in a fixed order.
//!
//! A goal `exists w. B` needs a term before the search can take a step, and the search
//! walks *steps* and not terms - so a goal whose only missing piece is `w` has nothing to
//! try. This module is that piece: it writes down a bounded, deterministic list of terms
//! from the variables the goal and the frame already carry, and the search spends them.
//!
//! WHAT IT IS NOT: it is not the arithmetic. A witness that needs the frame's equations
//! solved (`Q0 - Q`, with the sign of a coordinate carried through) is `witness`, not this;
//! this module reaches the witnesses that are a variable, a constant, or a sum of a few
//! monomials. The two are complements and the caller tries the solve first.
//!
//! ## The order is the algorithm
//!
//! Measured on the sixteen goals of shape M2 in the hand-off's classification: with this
//! order, 8 of the 16 have their witness within the cap, at ranks 3 to 11; the other 6 need
//! a witness of five or six monomials with coefficients of 2 to 4, which is the solve's job
//! and not this list's, and 2 have no `exists` step in their entry at all. Reordering the
//! frame's variables alphabetically drops that 8 to 7, which is why the order is written
//! down here rather than left to a sort.
//!
//! The order, from first to last:
//! 1. the goal's own free variables, in the order they appear;
//! 2. the binders the frame's hypotheses introduce - the names `obtain` opened;
//! 3. the rest of the frame's free variables.
//!
//! Inside that order: the constants `0`, `1`, `2`, `3`; then, when the goal carries a norm or
//! a determinant, the terms of that family; then one monomial at a time - the goal's own
//! monomials first - each offered as itself, at the coefficients `2`, `3` and `4`, and under
//! `S`; then sums of two, three and four monomials. A repeated monomial is its coefficient
//! (`m + m` is `2*m`). Monomials are a variable or a product of two.
//!
//! MEASURED ON THE LIBRARY'S OWN WITNESSES, and the numbers are why the order is this one:
//! of the 187 entries that state an `exists` step, the plain enumeration (variables, pairs,
//! sums, no constants beyond 1-3, no coefficients, no successor) reaches 96 inside the cap.
//! Adding the constant `0`, the coefficients, `S` of a monomial, and the goal's own monomials
//! first takes it to 137. The 50 that stay out are witnesses of five and six monomials, which
//! is the solve's shape and not this list's.
//!
//! ## A norm goal gets a norm witness first
//!
//! When the goal states a quadratic form - `u*u + u*v + v*v`, `u*u + v*v`, or the same with
//! the mixed term signed - the witness is in that family and not a free composition of the
//! frame's variables: the form is what the goal is about, and a candidate of another shape
//! costs the search a node to refute. So the family is written first, at every pair of the
//! frame's variables, with the pair the goal itself uses at the head of the list. The signed
//! form is written with `Neg`, which is the sign the kernel reads, and not with `Sub`,
//! which is a term the decision procedure does not unfold.
//!
//! WHY A TERM AND NOT A MATRIX: a matrix would be a second object with its own variables,
//! and the trust counter weighs variables first. The form is a term in the language the
//! proofs already use, so the witness costs nothing new.
//!
//! ## The cap
//!
//! [`CAP`] candidates, and no more: the search's own budget is 120 nodes, so a generator
//! that spends more than that per goal costs more than the search it feeds. A `None` from
//! [`witness_enum`] means *nothing was confirmed within the cap*, which is "keep searching
//! normally" and not "the goal is false".
//!
//! ## What the numbers in the comments are
//!
//! The measurements quoted here and in the commit are from a Python model of this order and
//! of the kernel's polynomial comparison - not from this code running. They are the shape of
//! the cost, and the first run on the kernel is what confirms them.

use std::borrow::Cow;

use crate::kernel::{self, Env, Prop, Term};
use crate::show;

/// How many candidates one goal is allowed.
///
/// The number is the search's node cap and not a tuning knob: a generator that costs more
/// per goal than the walk it feeds is a loss whatever it closes.
pub const CAP: usize = 120;

/// How many monomials one candidate may add.
const TERMS: usize = 4;

/// The constants the enumeration offers, before any variable.
///
/// Zero is first because it is the witness of a goal that states a cancellation - the library
/// has thirty-one of them - and it is the one candidate no variable can stand in for.
const CONSTANTS: [u128; 4] = [0, 1, 2, 3];

/// The coefficients a single monomial is offered at.
///
/// The library's witnesses use 1, 2, 3 and 4; a coefficient is a repeated summand and costs
/// nothing new, which is the same reason a norm is a term and not a matrix.
const COEFFICIENTS: usize = 4;

/// The variables the enumeration may use, in the order it may use them.
///
/// The goal's own first, then the names the frame's hypotheses bind existentially (what
/// `obtain` opens), then everything else the frame mentions. See the module comment for why
/// this order and not an alphabetical one.
pub fn variables<'a>(goal: &'a Prop, frame: &'a [Prop]) -> Vec<Cow<'a, str>> {
    variables_with(goal, frame, &[])
}

/// The same, with the names the kernel's frame holds in scope.
///
/// `in_scope` is `tactics::Goal::vars()` - the binders `intros` and `obtain` opened, in the
/// order they were introduced. A frame built from propositions alone cannot see those names:
/// a binder leaves its name in the scope and not in any hypothesis, so a caller that has the
/// real frame passes it here and the order is the kernel's and not a model of it.
pub fn variables_with<'a>(
    goal: &'a Prop,
    frame: &'a [Prop],
    in_scope: &'a [String],
) -> Vec<Cow<'a, str>> {
    // A name the frame already holds is borrowed, and the names `free_vars` walks out
    // of a proposition are the only ones this list has to own: it builds them itself
    // and there is no second owner to borrow them from.
    let mut out: Vec<Cow<'a, str>> = show::free_vars(goal).into_iter().map(Cow::Owned).collect();
    for name in in_scope {
        if !out.iter().any(|n| &**n == name.as_str()) {
            out.push(Cow::Borrowed(name.as_str()));
        }
    }
    for hyp in frame {
        opened(hyp, &mut out);
    }
    for hyp in frame {
        for name in show::free_vars(hyp) {
            if !out.iter().any(|n| &**n == name.as_str()) {
                out.push(Cow::Owned(name));
            }
        }
    }
    out
}

/// The names a proposition binds with `exists`, outermost first.
fn opened<'a>(p: &'a Prop, out: &mut Vec<Cow<'a, str>>) {
    match p {
        Prop::Exists(name, body) => {
            if !out.iter().any(|n| &**n == name.as_str()) {
                out.push(Cow::Borrowed(name.as_str()));
            }
            opened(body, out);
        }
        Prop::All(_, body) => opened(body, out),
        Prop::AllTy(_, _, body) => opened(body, out),
        Prop::Imp(a, b) => {
            opened(a, out);
            opened(b, out);
        }
        Prop::And(a, b) | Prop::Or(a, b) => {
            opened(a, out);
            opened(b, out);
        }
        Prop::Eq(..) | Prop::False | Prop::Call(..) => {}
    }
}

/// A monomial, held as the names it is built from: one variable, or a product of two.
///
/// The list a goal is offered is a list of shapes, and a shape is its names. Holding the
/// names and building the term where it is offered means a monomial that is offered at
/// four coefficients and under `S` is written five times and copied none: the term is the
/// candidate, and every candidate in the list is its own.
type Mono<'a> = (&'a str, Option<&'a str>);

/// The term a monomial is.
fn monomial_term(m: Mono<'_>) -> Term {
    match m {
        (a, None) => Term::var(a),
        (a, Some(b)) => Term::mul(Term::var(a), Term::var(b)),
    }
}

/// The monomials the enumeration may use: one variable, or a product of two.
fn monomials<'a>(vars: &'a [Cow<'a, str>]) -> Vec<Mono<'a>> {
    let mut out: Vec<Mono<'a>> = vars.iter().map(|name| (&**name, None)).collect();
    for (i, a) in vars.iter().enumerate() {
        for b in vars[i..].iter() {
            out.push((&**a, Some(&**b)));
        }
    }
    out
}

/// The products of two variables that appear in a term, in the order they appear.
fn term_products<'a>(t: &'a Term, out: &mut Vec<(&'a str, &'a str)>) {
    match t {
        Term::Var(_) | Term::Lit(_) | Term::Name(_) => {}
        Term::Succ(a) | Term::Neg(a) | Term::Lam(_, a) => term_products(a, out),
        Term::Sub(a, b) => {
            term_products(a, out);
            term_products(b, out);
        }
        Term::App(head, args) => {
            if let (Term::Name(name), 2) = (head.as_ref(), args.len()) {
                if name.as_str() == "mul" {
                    if let (Term::Var(a), Term::Var(b)) = (&args[0], &args[1]) {
                        out.push((a.as_str(), b.as_str()));
                    }
                }
            }
            term_products(head, out);
            for a in args {
                term_products(a, out);
            }
        }
    }
}

/// The products of two variables that appear in a proposition, in the order they appear.
fn prop_products<'a>(p: &'a Prop, out: &mut Vec<(&'a str, &'a str)>) {
    match p {
        Prop::Eq(a, b) => {
            term_products(a, out);
            term_products(b, out);
        }
        Prop::All(_, b) | Prop::Exists(_, b) => prop_products(b, out),
        Prop::AllTy(_, _, b) => prop_products(b, out),
        Prop::Imp(a, b) | Prop::And(a, b) | Prop::Or(a, b) => {
            prop_products(a, out);
            prop_products(b, out);
        }
        Prop::False => {}
        Prop::Call(_, args) => {
            for a in args {
                term_products(a, out);
            }
        }
    }
}

/// The pair whose square, mixed product and square all appear in the goal, when one does.
///
/// `u*u + u*v + v*v` and `u*u + v*v` are the two forms the library's statements carry, and
/// the pair is the goal's own: a goal that states a form over `(m, n)` is about `(m, n)` and
/// not about whatever pair the enumeration happens to reach first.
fn norm_shape<'a>(prods: &[(&'a str, &'a str)]) -> Option<(&'a str, &'a str)> {
    for &(a, b) in prods {
        if a == b {
            continue;
        }
        let square = |x: &str| prods.iter().any(|&(p, q)| p == x && q == x);
        let mixed = |x: &str, y: &str| {
            prods.iter().any(|&(p, q)| (p == x && q == y) || (p == y && q == x))
        };
        if square(a) && square(b) && mixed(a, b) {
            return Some((a, b));
        }
    }
    None
}

/// The forms of the norm family, at every ordered pair of the frame's variables.
///
/// The goal's own pair first, then the rest in the order the variables are listed. Three
/// shapes per pair: the plus form, the signed form, and the two-square form. The signed
/// form is `u*u + Neg(u*v) + v*v`: `Neg` is the sign the kernel's polynomial reads, and
/// `Sub` is a term it does not unfold.
fn norm_family(vars: &[Cow<'_, str>], first: Option<(&str, &str)>) -> Vec<Term> {
    let mut pairs: Vec<(&str, &str)> = Vec::new();
    if let Some((a, b)) = first {
        pairs.push((a, b));
        pairs.push((b, a));
    }
    for a in vars {
        for b in vars {
            let (a, b) = (&**a, &**b);
            if a != b && !pairs.iter().any(|&(x, y)| x == a && y == b) {
                pairs.push((a, b));
            }
        }
    }
    let mut out = Vec::new();
    for (a, b) in pairs {
        let square = |x: &str| Term::mul(Term::var(x), Term::var(x));
        let mixed = Term::mul(Term::var(a), Term::var(b));
        out.push(Term::add(
            Term::add(square(a), Term::mul(Term::var(a), Term::var(b))),
            square(b),
        ));
        out.push(Term::add(
            Term::add(square(a), Term::Neg(Box::new(mixed))),
            square(b),
        ));
        out.push(Term::add(square(a), square(b)));
    }
    out
}

/// The candidates, in the order the enumeration reaches them, at most [`CAP`].
///
/// The goal has to be an existential and its body must not be one: one witness at a time is
/// what the caller can spend, and a body that is itself an `exists` needs the second witness
/// after the first step has been taken.
pub fn candidates(goal: &Prop, frame: &[Prop]) -> Vec<Term> {
    candidates_with(goal, frame, &[])
}

/// The same list, with the names the kernel's frame holds in scope.
///
/// See [`variables_with`]: `in_scope` is the frame's binder names in the order the kernel
/// introduced them, and a caller that has the real frame passes them so the order is the
/// kernel's own and not a model of it.
pub fn candidates_with(goal: &Prop, frame: &[Prop], in_scope: &[String]) -> Vec<Term> {
    match goal {
        Prop::Exists(_, body) if !matches!(**body, Prop::Exists(..)) => {}
        _ => return Vec::new(),
    }
    let vars = variables_with(goal, frame, in_scope);
    if vars.is_empty() {
        return Vec::new();
    }
    let mut out: Vec<Term> = CONSTANTS.iter().map(|n| Term::lit(*n)).collect();
    // A goal that states a quadratic form gets the form's family before anything else: the
    // witness of a norm goal is a norm, and a candidate of another shape costs the search a
    // node to refute.
    let mut prods = Vec::new();
    if let Prop::Exists(_, body) = goal {
        prop_products(body, &mut prods);
    }
    if let Some(pair) = norm_shape(&prods) {
        for term in norm_family(&vars, Some(pair)) {
            out.push(term);
            if out.len() >= CAP {
                out.truncate(CAP);
                return out;
            }
        }
    }
    // One monomial at a time, the goal's own first: a term, its coefficients, and its
    // successor. The library's witnesses use the coefficients 2, 3 and 4, and `S(t)` on a
    // single monomial is how a remainder and a successor are written.
    let mut singles = own_monomials(goal);
    for m in monomials(&vars) {
        if !singles.contains(&m) {
            singles.push(m);
        }
    }
    for &m in &singles {
        for copies in 1..=COEFFICIENTS {
            let mut term = monomial_term(m);
            for _ in 1..copies {
                term = Term::add(term, monomial_term(m));
            }
            out.push(term);
        }
        out.push(Term::succ(monomial_term(m)));
        if out.len() >= CAP {
            out.truncate(CAP);
            return out;
        }
    }
    // Then sums of two, in the same order, and sums of three and four after them.
    let mut acc: Vec<usize> = Vec::with_capacity(TERMS);
    for k in 2..=TERMS {
        if add_combinations(&singles, k, 0, &mut acc, &mut out) {
            break;
        }
    }
    out.truncate(CAP);
    out
}

/// The products of two variables that appear in the goal's own statement.
///
/// The user's rule for a witness: its monomials come from the shape of the goal and not
/// from a blind composition. So the products the goal itself writes are offered first and
/// the rest of the pairs after them.
fn own_monomials(goal: &Prop) -> Vec<Mono<'_>> {
    let mut prods = Vec::new();
    prop_products(goal, &mut prods);
    let mut out: Vec<Mono<'_>> = Vec::new();
    for &(a, b) in &prods {
        let m = (a, Some(b));
        if !out.contains(&m) {
            out.push(m);
        }
    }
    out
}

/// Every sum of `k` monomials whose indices do not decrease, in that order.
///
/// Returns `true` when the cap was reached, which is the only reason to stop early: the
/// list is a prefix of one order and a prefix is all the caller can afford.
fn add_combinations(
    monos: &[Mono<'_>],
    k: usize,
    start: usize,
    acc: &mut Vec<usize>,
    out: &mut Vec<Term>,
) -> bool {
    if acc.len() == k {
        let mut term = monomial_term(monos[acc[0]]);
        for slot in acc.iter().skip(1) {
            term = Term::add(term, monomial_term(monos[*slot]));
        }
        out.push(term);
        return out.len() >= CAP;
    }
    for i in start..monos.len() {
        acc.push(i);
        if add_combinations(monos, k, i, acc, out) {
            return true;
        }
        acc.pop();
    }
    false
}

/// The witness the kernel confirms, or `None`.
///
/// The same signature as the solve's `witness`, so a caller tries one and then the other
/// with the same code. A candidate is returned only when substituting it into the goal's
/// body gives a proposition `identity` closes - that is the kernel's own decision and not a
/// guess, so a `Some` here is a step the caller can take without checking it again.
///
/// The other candidates are not worthless: they are what a caller iterates when it wants to
/// try a step and let the search continue. [`candidates`] is that list, and it is the part
/// that reaches the goals whose body needs the frame; this function is the part that can
/// say yes on its own.
pub fn witness_enum(goal: &Prop, frame: &[Prop]) -> Option<Term> {
    witness_enum_with(goal, frame, &[])
}

/// The same, with the frame's binder names in scope.
pub fn witness_enum_with(goal: &Prop, frame: &[Prop], in_scope: &[String]) -> Option<Term> {
    // One binder and one term: `subst_var` is the kernel's own single-name substitution,
    // so the body is read in place and the binder's name is borrowed rather than copied
    // into a map that holds it once.
    let Prop::Exists(name, body) = goal else {
        return None;
    };
    let env = Env::nat();
    for candidate in candidates_with(goal, frame, in_scope) {
        let Ok(instance) = kernel::subst_var(body, name, &candidate) else {
            continue;
        };
        if kernel::identity(&env, &instance).is_ok() {
            return Some(candidate);
        }
    }
    None
}

/// The witness a goal writes down, when it writes one.
///
/// `Le(a, b (witness t))` carries `t` in the source, and the elaborated `Prop` does not: the
/// inequality becomes `exists k. a + k = b` and what survives is the binder's name, not the
/// term. So a goal that already says what its witness is needs a reader on the SOURCE
/// statement, and this is it - the cheapest candidate there is, because the goal wrote it
/// down.
///
/// A bare name is a binder and not a witness (`(witness k)` names the existential's binder),
/// so it answers `None` and the enumeration is asked instead.
pub fn written_witness(statement: &crate::source::Term) -> Option<Term> {
    use crate::source::Term as S;
    match statement {
        // A bare name is a binder and not a witness, and the check is an `if let`
        // rather than a `match` so there is no second catch-all arm to declare.
        S::Le(_, _, witness) => {
            if matches!(witness.as_ref(), S::Ident(_)) {
                None
            } else {
                from_source(witness.as_ref())
            }
        }
        S::Eq(a, b) | S::Arrow(a, b) | S::And(a, b) | S::Or(a, b) => {
            written_witness(a).or_else(|| written_witness(b))
        }
        S::All(_, b) | S::Exists(_, b) => written_witness(b),
        _ => {
            rutrix_base::law!(catchall);
            None
        }
    }
}

/// A source term as the kernel's term, for the arithmetic a witness is written in.
///
/// A `Pow`, an `Eq` and the propositions are refused: a witness is a term over `+`, `*`, the
/// successor and the numerals, and anything else is a statement and not a value.
fn from_source(t: &crate::source::Term) -> Option<Term> {
    use crate::source::Term as S;
    match t {
        S::NatLit(n) => Some(Term::lit(*n)),
        S::Ident(name) => Some(Term::var(name)),
        S::Neg(a) => Some(Term::Neg(Box::new(from_source(a)?))),
        S::Add(a, b) => Some(Term::add(from_source(a)?, from_source(b)?)),
        S::Mul(a, b) => Some(Term::mul(from_source(a)?, from_source(b)?)),
        S::Succ(a) => Some(Term::succ(from_source(a)?)),
        S::App(head, args) => {
            let S::Ident(name) = head.as_ref() else {
                return None;
            };
            let mut out = Vec::with_capacity(args.len());
            for a in args {
                out.push(from_source(a)?);
            }
            Some(Term::call(name, out))
        }
        _ => {
            rutrix_base::law!(catchall);
            None
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(name: &str) -> Term {
        Term::var(name)
    }

    #[test]
    fn the_goal_s_variables_come_before_the_ones_an_obtain_opened() {
        // `exists w. a + w = b` in a frame whose hypothesis opened `zz`: the goal's own
        // `a` and `b` are listed before `zz`, which is the ordering the measurements say
        // decides whether the witness is reached at all.
        let goal = Prop::Exists(
            String::from("w"),
            Box::new(Prop::Eq(
                Term::add(v("a"), v("w")),
                v("b"),
            )),
        );
        let frame = vec![Prop::Exists(
            String::from("zz"),
            Box::new(Prop::Eq(v("zz"), v("a"))),
        )];
        let vars: Vec<Cow<'_, str>> = variables(&goal, &frame);
        assert_eq!(
            vars.iter().map(|n| &**n).collect::<Vec<_>>(),
            vec!["a", "b", "zz"],
            "goal, then the opened name"
        );
    }

    #[test]
    fn a_candidate_the_kernel_confirms_is_returned() {
        // `exists w. a + w = a + b` with `w = b`: the body is an identity, so the
        // enumerator can say yes without the frame.
        let goal = Prop::Exists(
            String::from("w"),
            Box::new(Prop::Eq(
                Term::add(v("a"), v("w")),
                Term::add(v("a"), v("b")),
            )),
        );
        assert_eq!(witness_enum(&goal, &[]), Some(v("b")));
    }

    #[test]
    fn a_goal_that_is_not_an_existential_has_no_candidates() {
        let goal = Prop::Eq(v("a"), v("a"));
        assert!(candidates(&goal, &[]).is_empty());
    }

    #[test]
    fn a_norm_goal_is_offered_its_own_form_first() {
        // The goal states `a*a + a*b + b*b`, so that form at the goal's own pair is the
        // first candidate after the constants - not a free composition of the variables.
        let form = || {
            Term::add(
                Term::add(Term::mul(v("a"), v("a")), Term::mul(v("a"), v("b"))),
                Term::mul(v("b"), v("b")),
            )
        };
        let goal = Prop::Exists(
            String::from("w"),
            Box::new(Prop::Eq(
                Term::add(form(), v("w")),
                Term::mul(v("n"), v("n")),
            )),
        );
        let list = candidates(&goal, &[]);
        assert_eq!(list[4], form(), "the goal's own norm is the first shape offered");
    }

    #[test]
    fn a_goal_that_writes_its_witness_is_read() {
        let statement = crate::source::parse_term_text("a <= b (witness (a + b))").expect("parses");
        assert_eq!(written_witness(&statement), Some(Term::add(v("a"), v("b"))));
    }

    #[test]
    fn a_bare_name_is_a_binder_and_not_a_witness() {
        let statement = crate::source::parse_term_text("a <= b (witness k)").expect("parses");
        assert_eq!(written_witness(&statement), None);
    }

    #[test]
    fn the_list_stops_at_the_cap() {
        let goal = Prop::Exists(
            String::from("w"),
            Box::new(Prop::Eq(v("w"), v("a"))),
        );
        let frame: Vec<Prop> = ["a", "b", "c", "d", "e", "f", "g"]
            .iter()
            .map(|n| Prop::Eq(v(n), v(n)))
            .collect();
        let list = candidates(&goal, &frame);
        assert_eq!(list.len(), CAP, "the cap is the whole list");
    }
}
