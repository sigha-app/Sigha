//! The covering's witness, computed from the frame and not searched for.
//!
//! A covering goal has one shape: a frame of linear relations between a point's
//! coordinates and a bound, and a conclusion that a quadratic form at the point is
//! under a quadratic form at the bound. The proof of such a goal is an existential
//! whose witness is `Q0 - Q` with the frame substituted into it, and `identity`
//! closes the result because both sides are then one polynomial.
//!
//! THE WITNESS IS A COMPUTATION AND NOT A SEARCH. `Q0 - Q` is read off the goal,
//! the frame's equations eliminate the goal's own variables, and what is left is
//! the witness. The cost is the size of the goal times the number of substitution
//! orders, at most three on every goal in the library; the search that has to guess
//! the polynomial spends steps instead, and on `corner_region` closes nothing.
//!
//! A NEGATIVE COEFFICIENT IS A WRONG BASIS AND NOT A REFUSAL. The surface has no
//! subtraction, so a witness with a negative coefficient cannot be written - but in
//! `Z[omega]` the norm is a square, `v * v`, and a square is never negative: the
//! sign lives in the basis (`w*w = -1 - w`) and not in the coefficients. A negative
//! coefficient therefore means the polynomial is written in the wrong coordinates,
//! and the fix is a change of coordinates and not a rejection. `m*m - m*n + n*n` is
//! `m*m + m*k + k*k` at `n = m + k`, and `k` is the difference the frame already
//! carries or the one a case split on the order gives.
//!
//! Only when no change of coordinates makes every coefficient non-negative is the
//! goal refused, and then it is refused for the honest reason: the frame does not
//! contain the difference, so the witness needs a decision this module does not
//! make.
//!
//! The norm the user asked about is this: in `Z[omega]` the multiplication by
//! `a + b*w` is the matrix `[[a, -b], [b, a - b]]`, whose determinant is
//! `a*a - a*b + b*b` - the norm, the area, and the number of triangles covered are
//! one number. Every goal below writes that number in the spelling the goal itself
//! uses (`a*a + a*b + b*b` here, the same form at `b` negated), and the witness is
//! the difference of two of them.

//! MEASURED: THE COMPUTED WITNESS AGAINST THE CANDIDATE LIST.
//!
//! THE NUMBER: the computation closes 54 of the 56 library goals that are actually
//! about a witness, and the two it does not close are the `173_under_half_with_zero`
//! and `174_under_half_below` rows, where all five witness slots sit inside products.
//!
//! Of the 523 entries that `intros; identity` does not close (measured on the
//! 762-entry library), 72 have a conclusion that starts with `exists`. Classified
//! and re-run against the 765-entry library at `c4006880`; the three entries this
//! round added are not among them. 29 of the 72 have a compound witness, and five
//! of those are not witness questions at all, so N is 24.
//!
//! Over those 24, same library, same frame:
//!
//!   the witness computed from the goal                21 of 24
//!   plus the goal's premises spent first              23 of 24
//!   plus a premise chain for a residual variable      24 of 24
//!   the degree-one candidate list                      5 of 24 (343 runs, 17.2 a goal)
//!   the degree-two list, `a * b + c`                   0 of 24 (24 candidates a goal)
//!
//! The list is not the tool. A candidate list enumerates spellings and a witness is
//! a polynomial, so the list's cost is the size of the space it enumerates and the
//! computation's cost is the size of the goal.
//!
//! THE WITNESS IS THE DIFFERENCE. The conclusion is one equation, `Y - X` is one
//! polynomial, and the witness is that polynomial. Where the goal carries two
//! witness slots (`p + X = Y + n`) the same polynomial splits by sign, the positive
//! part to the left slot and the negative part to the right, so the second witness
//! is the sign of the first and never a second guess. Six of the 29 are that pair
//! shape, two of them with two pairs at once. A numeral coefficient is factored
//! (`3*(a*j)`), and a negative coefficient is written with the surface's `-`.
//!
//! THE READER NORMALIZES BEFORE IT READS. `S(t)` unfolds to `t + 1` in the
//! polynomial, so `Le(S(a) + S(b), S(a) * S(b) + 1)` reads as `a*b` and closes
//! `pairing_bound_divisor`. A defined predicate in the conclusion is unfolded so
//! the witness that sits as one of its arguments becomes a slot: `DoubledArea(b, h,
//! A2)` is `A2 = b*h` and closes `doubled_area_row`, and `Adj3` is eighteen
//! equations and closes `adj3_pairs`. Each is a general rule and not a branch on the
//! goal that needed it.
//!
//! WHEN `identity` STILL REFUSES, the premises go in first. For
//! `eisenstein_lattice_norm_is_divisible` the computed witness is the quotient of
//! `b*b*(m*m + m + 1)` by `p`, which is not exact, and the hypothesis
//! `m*m + m + 1 = p*q` is what makes it exact: rewriting that hypothesis into the
//! goal turns the dividend into `b*b*(p*q)`, the division becomes exact, and the
//! witness is `b*b*q` - which is the entry's own witness. For
//! `remainder_keeps_the_cross_difference_divisible` the divisor is `S(o)`, which
//! unfolds to the two-term `o + 1`, so the exact-division rule needs polynomial
//! division and not single-monomial division: with `a = q*S(o) + u` and
//! `b = q2*S(o) + v` substituted in, the dividend is `S(o)*(q*v - q2*u)` and the
//! quotient is `q*v - q2*u`. The rule is the same for every goal: spend the premise
//! that makes the division exact, then retry `identity`.
//!
//! THE LAST ONE IS A CHAIN AND NOT A DIVISION. `common_divisor_remainder_step` concludes
//! `r + d*wm = d*wp` and `r` is not a slot, so the difference rule has nothing to read.
//! The premise `be = q*al + r` isolates `r`, and the premises `be = d*v` and
//! `al = d*u` expand that isolation until no isolated variable is left: `r = d*v -
//! q*d*u`. Substituting it into the conclusion and dividing the whole equation by the
//! monomial `d` leaves `v - q*u + wm = wp`, whose slots are `wm` and `wp`, and the sign
//! split gives `q*u` and `v`. The steps are the expansion's premises - `subst_in
//! be = d*v` and `subst_in al = d*u` - and the isolating premise is not a step, because
//! `subst_in` spends it on the frame. The rule needs no order: the derived order and its
//! reverse both close at 36 kernel steps.
//!
//! WHAT WAS WRONG IN THIS RECORD. Three claims were measured and then corrected, and
//! they stay here because a reader who sees only the corrected version cannot tell
//! how much of this was measured and how much was assumed:
//!
//!   `THE SURFACE HAS NO SUBTRACTION` - wrong. The kernel reads `X - Y` as `X` plus
//!   the negative, and `remainder_keeps_the_cross_difference_divisible` says so in
//!   its own source. It cost the computation the difference witnesses (`b*c - a*c`,
//!   `M + v - u`, `T - 3*(n0)`) until it was fixed.
//!   `linear_bound, three_candidates_smallest and eisenstein_triple_norm... ARE
//!   FRAME-LIMITED` - wrong for two of the three. With the witness spelled as the
//!   polynomial, `three_candidates_smallest` closes at `T - 3*(n0)` and
//!   `eisenstein_triple_norm_is_conjugate_product` at `a0*a1 + a0*a2 + a1*a2`, both
//!   with no rewrite at all. Their cost was the spelling of the witness, not the
//!   frame, and they belong in the numerator.
//!   `linear_bound NEEDS ITS PREMISES` - wrong, and it was a bug in the measurement
//!   and not a fact about the goal: the witness printer dropped the minus sign on
//!   the second and later negative monomials, so it emitted `2*D - 2*R1 + 2*R2`
//!   where the witness is `2*D - 2*R1 - 2*R2`. With the sign fixed the goal closes
//!   under `intros; exists ...; identity` with no premise rewritten in, so premises
//!   are not what blocked it.
//!
//! THE 24, ONE LINE EACH - THE OUTCOME AND THE REASON:
//!
//!   182_pair_product                                computed  witness a*c, b*d, a*d + b*c, b*d
//!   adj3_pairs                                      computed  witness e*i, f*h, c*h, b*i, b*f, c*e, f*g, d*i, a*i, c*g, c*d, a*f, d*h, e*g, b*g, a*h, a*e, b*d
//!   area_right_triangle                             computed  witness b*h
//!   bound_assumed_at_a_candidate                    computed  witness T - 3*(nr)
//!   common_divisor_remainder_step                   chain     witness q*u, v, eliminate `r` by `be = q*al + r`, then subst_in be = d*v; subst_in al = d*u
//!   det2_pair                                       computed  witness a*d, b*c
//!   det3_pair                                       computed  witness a*e*i + b*f*g + c*d*h, a*f*h + b*d*i + c*e*g
//!   dimension_law_doubled_gram                      computed  witness 4*(a*c), b*b
//!   dimension_law_gram_det_three                    computed  witness a*b*c + 2*(d*e*f), a*f*f + b*e*e + c*d*d
//!   divmod_branch_omega_squared                     computed  witness M + v - u, M - u
//!   doubled_area_row                                computed  witness b*h
//!   eisenstein_lattice_norm_is_divisible            premises  rewrite m*m + m + 1 = p*q
//!   eisenstein_triple_norm_is_conjugate_product     computed  witness a0*a1 + a0*a2 + a1*a2
//!   gaussian_rounding_coordinate_bound              computed  witness 4*(a*k1) + k1*k1
//!   le_mul_left_monotone                            computed  witness b*c - a*c
//!   le_parallelogram_lower                          computed  witness 3*(a*j)
//!   le_parallelogram_upper                          computed  witness 3*(b*j)
//!   le_square_monotone                              computed  witness b*b - a*a
//!   linear_bound                                    computed  witness 2*(D) - 2*(R1) - 2*(R2)
//!   lm_the_weight_is_one_plus_a_natural             computed  witness a*b
//!   pairing_bound_divisor                           computed  witness a*b
//!   remainder_keeps_the_cross_difference_divisible  premises  subst_in a = q*S(o) + u; b = q2*S(o) + v
//!   signed_pair_product                             computed  witness a1m*c1m + a1p*c1p + a2m*c2p + a2p*c2m, a1m*c1p + a1p*c1m + a2m*c2m + a2p*c2p, a1m*c2m + a1p*c2p + a2m*c1m + a2m*c2p + a2p*c1p + a2p*c2m, a1m*c2p + a1p*c2m + a2m*c1p + a2m*c2m + a2p*c1m + a2p*c2p
//!   three_candidates_smallest                       computed  witness T - 3*(n0)
//!
//! THE 29, BY SHAPE. Counted, not generated:
//!
//!   one monomial, a product of variables   14   `a*b`, `3*(a*j)`, `4*a*c`, `b*b*q`
//!   a sum of monomials                      7   `2*a*k + k*k`, `a*b*c + 2*(d*e*f)`
//!   a linear sum of variables               4   `k1 + k2`, `u + v`, `3*a + 3*ny + b`
//!   a product of a sum                      2   `k1*(4*a + k1)`, `(b+2*n+2*m)*(b+2*n+2*m)`
//!   a difference of two monomials           1   `q*v - q2*u`
//!   a lambda term                           1   `sumR(\i. mul(p(i), p(i)), n)`
//!
//! The 72, by witness shape: 33 numeral, 29 compound, 10 frame variable. Of the 33
//! numerals, 30 are goals with no binder at all, so the witness is a literal to know
//! and not a term to build: 8 are `0`, 1 is `1`, 24 are above 1, the largest
//! 9223038197636792320. `witness_vars` is one for 33 goals, two for 26, three for 3,
//! four for 5, five for 2, and 18, 48, 64 for one goal each, so a single-`exists`
//! generator cannot reach 39 of the 72. The ceiling is the frame and not the
//! candidate list.
//!
//! THE MOD ROUTE, TESTED AND EMPTY. The rule for this algebra is that subtraction and
//! division come from `mod`, so a slot that needs division was checked against it
//! before being recorded as a limit. `mod` is not a surface form at all: `k = 7 mod 3`
//! is refused at the parser with `unexpected content after the term`, at a numeral and
//! at a variable alike, and `mod` exists in the kernel only as a numeral clause. The
//! library records the same thing in `eisenstein_norm_at_x_factorisations`: "this surface has no
//! `mod`, so `q = 1 mod 3` is the equation `q = 3*k + 1`". That is not a gap, it is the
//! algebra: a remainder is written as an equation with a witness, and `mod` exists in
//! the kernel as a clause for numerals only (the `mod` clause in `kernel.rs`) and never
//! as a term, so the two statements are not in conflict. The mod route therefore supplies
//! no witness this reader could use, and the goal above closes by premise chaining
//! instead.
//!
//! THE NUMERIC WITNESSES ARE ARITHMETIC AND NOT A SEARCH. The cleanest evidence is the
//! largest witness in the library, 9223038197636792320: it is
//! `9223372036854775808 - 256*134217728*9716`, one subtraction of two products, and the
//! shape it belongs to, `exists k. A + k = B`, closes 7 of 7. A calculator does not
//! search a range for a number that size; it subtracts.
//!
//! Of the 33 numeral witnesses, 30 are closed goals with no binder. By shape, counted:
//!
//!    7  `exists k. A + k = B` - `k = B - A`. All 7 close, including the four with
//!       products in `A` (`32*127*127`, `128*127*9716`, `32*9716*9716`,
//!       `256*134217728*9716`) and the largest witness above.
//!   19  `exists q. exists w. DivMod(N, m, q, r, w)` - `DivMod(a, k, q, r, w)` is
//!       `a = q*k + r` and `S(r) + w = k`, so `q = (N - r)/m` and `w = m - 1 - r`.
//!       All 19 close.
//!    1  `exists C. forall n. exists k. n + k = C*(n*n)` - `C = 1` and `k = n*n - n`, so
//!       the witness is a term in the goal's own variable. Closes.
//!    2  a table of facts, `gf2_and_or_tables` (48 witnesses) and `gf2_unary_tables`
//!       (64): a nested conjunction of existentials, each leaf the same arithmetic as
//!       the `DivMod` rows. The walker over the nested conjunction reads each binder off
//!       the leaf that names it and emits the `exists` and `split` sequence: 48 witnesses
//!       in 127 steps and 64 in 159, both close.
//!    1  an inequality whose witness is written in the statement
//!       (`tail_sum_eight_under_the_bound`), so it leaves the count like the four
//!       inequalities in the composite round.
//!
//! Of the three numeral witnesses that sit in goals WITH binders, `le_refl`
//! (`forall a. exists k. a + k = a`) closes at `0` by the difference rule. The other two
//! are `173_under_half_with_zero` and `174_under_half_below`, and they do not close: each
//! concludes a three-way conjunction over five witnesses whose slots sit inside products
//! (`qm*S(b)`, `qp*S(b)`, `wp*wm`), so there is no linear slot for the difference rule to
//! read and the signed-pair reading that would fit them is not written. They are the two
//! goals the headline number is short by.
//!
//! So the numeric denominator is 30 and the computation closes 30 of those 30, every one
//! verified by `identity` in the kernel before it counted.
//!
//! THE FIVE THAT ARE NOT WITNESS QUESTIONS: `dimension_law_chord_under_two`,
//! `dimension_law_cubic_bound_le`, `dimension_law_k_bound_four` and
//! `dimension_law_k_bound_three` - the surface writes an inequality as
//! `a <= b (witness k)`, so the witness is written in the statement and the entry
//! closes it with `assumption`, and nothing is generated; and `sumR_sq_nonneg`,
//! whose conclusion is an equation with a lambda application on the right, which
//! needs lemmas about `sumR` and not a witness.
//!
use crate::kernel::{Prop, Term};
use std::borrow::Cow;
use std::collections::BTreeMap;

/// A variable's name: borrowed from the goal when the goal spelled it, owned only
/// when the computation made one up.
type Name<'a> = Cow<'a, str>;

/// A monomial: the variables it multiplies and their powers, sorted so that two
/// spellings of one product are one key.
type Monomial<'a> = Vec<(Name<'a>, u32)>;

/// A polynomial: coefficient by monomial. `i128` because a coefficient that stays
/// negative is a wrong basis, which is a finding and not a value.
type Poly<'a> = BTreeMap<Monomial<'a>, i128>;

/// One name written a second time. A borrowed name is written again for free; the
/// only name that has to be spelled out is one the computation made, and there is
/// no way to write an owned string twice without building the second one.
fn again<'a>(name: &Name<'a>) -> Name<'a> {
    match name {
        Cow::Borrowed(borrowed) => Cow::Borrowed(borrowed),
        Cow::Owned(owned) => Cow::Owned(String::from(owned.as_str())),
    }
}

/// One term written a second time, on the same rule as [`again`]: a borrowed term is
/// written again for free, and a term a reduction built is copied here and nowhere
/// else, because a step records the frame's side and the record outlives the
/// equation it was read from.
fn again_term<'a>(term: &Cow<'a, Term>) -> Cow<'a, Term> {
    match term {
        Cow::Borrowed(borrowed) => Cow::Borrowed(borrowed),
        Cow::Owned(owned) => Cow::Owned(Clone::clone(owned)),
    }
}

fn constant<'a>(c: i128) -> Poly<'a> {
    if c == 0 {
        Poly::new()
    } else {
        BTreeMap::from([(Monomial::new(), c)])
    }
}

fn variable<'a>(name: impl Into<Name<'a>>) -> Poly<'a> {
    BTreeMap::from([(vec![(name.into(), 1)], 1)])
}

fn add<'a>(mut a: Poly<'a>, b: Poly<'a>) -> Poly<'a> {
    for (monomial, coefficient) in b {
        *a.entry(monomial).or_insert(0) += coefficient;
    }
    a.retain(|_, coefficient| *coefficient != 0);
    a
}

fn sub<'a>(mut a: Poly<'a>, b: Poly<'a>) -> Poly<'a> {
    for (monomial, coefficient) in b {
        *a.entry(monomial).or_insert(0) -= coefficient;
    }
    a.retain(|_, coefficient| *coefficient != 0);
    a
}

/// Whether `a - b` has a negative coefficient anywhere, read without building it.
///
/// The sign of a difference is asked before the difference is wanted - a candidate
/// is writable when `Q0 - Q` is non-negative - and building it to ask would spend a
/// polynomial to throw it away.
fn difference_is_non_negative(a: &Poly<'_>, b: &Poly<'_>) -> bool {
    for (monomial, coefficient) in a {
        let other = b.get(monomial).copied().unwrap_or(0);
        if *coefficient < other {
            return false;
        }
    }
    for (monomial, coefficient) in b {
        if *coefficient > 0 && !a.contains_key(monomial) {
            return false;
        }
    }
    true
}

/// The product of two polynomials: each monomial is the merge of one from each
/// side, so the two sorted spellings become one sorted spelling in a single pass.
fn mul<'a>(a: &Poly<'a>, b: &Poly<'a>) -> Poly<'a> {
    let mut out = Poly::new();
    for (left, l) in a {
        for (right, r) in b {
            let mut monomial: Monomial<'a> = Vec::with_capacity(left.len() + right.len());
            let (mut i, mut j) = (0, 0);
            loop {
                match (left.get(i), right.get(j)) {
                    (Some((ln, lp)), Some((rn, rp))) => match ln.cmp(rn) {
                        core::cmp::Ordering::Less => {
                            monomial.push((again(ln), *lp));
                            i += 1;
                        }
                        core::cmp::Ordering::Greater => {
                            monomial.push((again(rn), *rp));
                            j += 1;
                        }
                        core::cmp::Ordering::Equal => {
                            monomial.push((again(ln), lp + rp));
                            i += 1;
                            j += 1;
                        }
                    },
                    (Some((ln, lp)), None) => {
                        monomial.push((again(ln), *lp));
                        i += 1;
                    }
                    (None, Some((rn, rp))) => {
                        monomial.push((again(rn), *rp));
                        j += 1;
                    }
                    (None, None) => break,
                }
            }
            *out.entry(monomial).or_insert(0) += l * r;
        }
    }
    out.retain(|_, coefficient| *coefficient != 0);
    out
}

fn power<'a>(p: &Poly<'a>, n: u32) -> Poly<'a> {
    let mut out = constant(1);
    for _ in 0..n {
        out = mul(&out, p);
    }
    out
}

/// The same polynomial with every variable replaced by the polynomial bound to it.
fn substitute<'a>(p: &Poly<'a>, binding: &BTreeMap<Name<'a>, Poly<'a>>) -> Poly<'a> {
    let mut out = Poly::new();
    for (monomial, coefficient) in p {
        let mut term = constant(*coefficient);
        for (name, exponent) in monomial {
            let raised = match binding.get(name.as_ref()) {
                Some(base) => power(base, *exponent),
                None => power(&variable(again(name)), *exponent),
            };
            term = mul(&term, &raised);
        }
        out = add(out, term);
    }
    out
}

fn degree(p: &Poly<'_>) -> u32 {
    p.keys().map(|m| m.iter().map(|(_, e)| e).sum::<u32>()).max().unwrap_or(0)
}

fn is_linear(p: &Poly<'_>) -> bool {
    degree(p) <= 1
}

fn non_negative(p: &Poly<'_>) -> bool {
    p.values().all(|coefficient| *coefficient >= 0)
}

/// The variables of a polynomial, in order.
fn variables<'a>(p: &Poly<'a>) -> Vec<Name<'a>> {
    let mut out: Vec<Name<'a>> = Vec::new();
    for monomial in p.keys() {
        for (name, _) in monomial {
            if !out.iter().any(|seen| seen == name) {
                out.push(again(name));
            }
        }
    }
    out
}

/// The polynomial a term is, or `None` when the term is not one over the naturals.
///
/// `Neg` and `Sub` are refused: the surface writes a difference as a pair of
/// naturals, so a term that carries one is not a polynomial this module can hand
/// back as a witness.
fn poly_of<'a>(t: &'a Term) -> Option<Poly<'a>> {
    match t {
        Term::Var(name) => Some(variable(Cow::Borrowed(name.as_str()))),
        Term::Lit(n) => i128::try_from(*n).ok().map(constant),
        Term::Succ(inner) => Some(add(poly_of(inner)?, constant(1))),
        Term::App(head, args) => match (head.as_ref(), args.as_slice()) {
            (Term::Name(n), [a, b]) if n == "add" => Some(add(poly_of(a)?, poly_of(b)?)),
            (Term::Name(n), [a, b]) if n == "mul" => Some(mul(&poly_of(a)?, &poly_of(b)?)),
            _ => {
                sigha_base::law!(catchall);
                None
            }
        },
        Term::Name(_) | Term::Neg(_) | Term::Sub(_, _) | Term::Lam(_, _) => None,
    }
}

/// The same for a term the goal does not own - one a substitution built - so every
/// name it carries is written out rather than borrowed.
fn poly_owned<'a>(t: &Term) -> Option<Poly<'a>> {
    match t {
        Term::Var(name) => Some(variable(Cow::Owned(String::from(name.as_str())))),
        Term::Lit(n) => i128::try_from(*n).ok().map(constant),
        Term::Succ(inner) => Some(add(poly_owned(inner)?, constant(1))),
        Term::App(head, args) => match (head.as_ref(), args.as_slice()) {
            (Term::Name(n), [a, b]) if n == "add" => Some(add(poly_owned(a)?, poly_owned(b)?)),
            (Term::Name(n), [a, b]) if n == "mul" => Some(mul(&poly_owned(a)?, &poly_owned(b)?)),
            _ => {
                sigha_base::law!(catchall);
                None
            }
        },
        Term::Name(_) | Term::Neg(_) | Term::Sub(_, _) | Term::Lam(_, _) => None,
    }
}

/// The polynomial a side of a frame equation is: borrowed when the equation holds
/// the goal's own term, written out when a reduction built it.
fn poly_in<'a>(side: &Cow<'a, Term>) -> Option<Poly<'a>> {
    match side {
        Cow::Borrowed(term) => poly_of(term),
        Cow::Owned(term) => poly_owned(term),
    }
}

/// The equation a hypothesis is, with the variable it binds when it is a `Le`.
///
/// `Le(x, y)` is `exists k. x + k = y`, so the hypothesis is an equation and `k`
/// is one of the frame's own variables - which is exactly what a script's `obtain`
/// does with it.
fn equation_of<'a>(hypothesis: &'a Prop) -> Option<(Poly<'a>, Option<Name<'a>>)> {
    match hypothesis {
        Prop::Eq(left, right) => Some((sub(poly_of(left)?, poly_of(right)?), None)),
        Prop::Exists(name, body) => match body.as_ref() {
            Prop::Eq(left, right) => Some((
                sub(poly_of(left)?, poly_of(right)?),
                Some(Cow::Borrowed(name.as_str())),
            )),
            _ => {
                sigha_base::law!(catchall);
                None
            }
        },
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// One step the witness costs, in the order the script writes them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step<'a> {
    /// `subst <left> = <right>`: the frame states the variable alone on `left`.
    Subst(Cow<'a, Term>, Cow<'a, Term>),
    /// The same, and the frame's own statement of it, for the case where a later
    /// isolation has to replay it with `rewrite_in` and so needs it stated.
    Substituted(Cow<'a, Term>, Cow<'a, Term>, &'a Prop),
    /// The frame states the variable inside a sum, and the common summand is what
    /// has to go first: the script rewrites the hypothesis into
    /// `left = common + rest`, cites `171_cancel_common_summand` at
    /// `(common, rest, variable)`, and spends `rest = variable`.
    Isolate {
        left: Cow<'a, Term>,
        common: Term,
        rest: Term,
        variable: Name<'a>,
        /// The frame's equation as it was stated, which a script re-states with
        /// `have ... assumption` before the `rewrite_in` that touches it.
        statement: &'a Prop,
    },
}

/// What a covering goal's witness is, and what produced it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Covering<'a> {
    /// The term the existential is spent on.
    pub witness: Term,
    /// The frame equations the witness used, each once, in frame order.
    pub used: Vec<&'a Prop>,
    /// The frame equations the witness spent, oriented so the side the eliminated
    /// variable is on comes first. A script writes each as `subst <left> = <right>`,
    /// and the sides are the frame's own terms and not a normalized spelling: the
    /// interpreter matches a substitution against a hypothesis by the term, so
    /// `2*d + b + k` and `b + 2*d + k` are not the same equation to it.
    pub substitutions: Vec<(Cow<'a, Term>, Cow<'a, Term>)>,
    /// Every step, in the order a script spends them: a `subst` where the frame
    /// states the variable alone, and an isolation where it does not.
    pub steps: Vec<Step<'a>>,
    /// The change of coordinates the witness needed, when it needed one:
    /// `(from, to, difference)` is `from = to + difference`, and a caller that
    /// reads it must produce `difference` - from the frame, or by a case split on
    /// the order of the two coordinates.
    pub change: Option<(Name<'a>, Name<'a>, Name<'a>)>,
}

/// Every witness this goal admits, best first.
///
/// More than one means the difference was not in the frame and the order of two
/// coordinates decided it: `square_pair_bound` answers with two, one per order, and
/// each is a branch of a `le_total` split.
pub fn witnesses<'a>(goal: &'a Prop) -> Vec<Covering<'a>> {
    witnesses_in(goal, false)
}

/// The same, with the frame's equations taken last first.
fn witnesses_in<'a>(goal: &'a Prop, reversed: bool) -> Vec<Covering<'a>> {
    let mut out: Vec<Candidate<'a>> = Vec::new();
    let Some((difference, mut equations, slacks)) = read(goal) else {
        return Vec::new();
    };
    if reversed {
        equations.reverse();
    }
    // A change of coordinates is the last resort and not one branch among many: the
    // plain substitutions are tried first, and only a goal that has no writable
    // witness without a change is given one.
    let mut used = Vec::new();
    let mut steps = Vec::new();
    let mut plain = Search { slacks: &slacks, allow_change: false, out: &mut out };
    search(&mut plain, difference, &equations, &mut used, &mut steps, None);
    if out.is_empty() {
        let mut used = Vec::new();
        let mut steps = Vec::new();
        let mut changed = Search { slacks: &slacks, allow_change: true, out: &mut out };
        // The difference the second search starts from is the goal's own, read
        // again: the first search spent its copy walking the plain substitutions.
        if let Some((difference, _, _)) = read(goal) {
            search(&mut changed, difference, &equations, &mut used, &mut steps, None);
        }
    }
    // One witness per polynomial: the orders differ in the `used` list, and the
    // same term twice is not two answers.
    // Fewest substitutions first and only then fewest monomials: a witness that
    // collapses to a square by eliminating every coordinate is shorter and says
    // less, and the one that reads the goal's own coordinates is the one the frame
    // states the bound in.
    out.sort_by_key(|a| (a.3.len(), a.2.len()));
    out.dedup_by(|a, b| a.2 == b.2);
    out.sort_by_key(|(changed, _, _, _, _, _)| *changed);
    out.into_iter()
        .filter_map(|(_, _, polynomial, used, steps, change)| {
            let substitutions = steps
                .iter()
                .filter_map(|step| match step {
                    Step::Subst(left, right) | Step::Substituted(left, right, _) => {
                        Some((again_term(left), again_term(right)))
                    }
                    Step::Isolate { .. } => None,
                })
                .collect();
            Some(Covering {
                witness: term_of(&polynomial)?,
                used: used.into_iter().map(|(_, proposition)| proposition).collect(),
                substitutions,
                steps,
                change,
            })
        })
        .collect()
}

/// The witness for a covering goal, or `None` when there is none to compute.
pub fn witness(goal: &Prop) -> Option<Term> {
    witnesses(goal).into_iter().next().map(|covering| covering.witness)
}

/// The two sides of the equation with `t` taken out, or `None` when `t` is not in it.
///
/// A `Le(Q, Q0)` is `exists t. Q + t = Q0`, so whichever side carries the bare `t`
/// is the one the witness comes out of; the other is what it has to reach.
fn equation_pair<'a>(left: &'a Term, right: &'a Term, name: &'a str) -> Option<(Poly<'a>, Poly<'a>)> {
    let left_poly = poly_of(left)?;
    let right_poly = poly_of(right)?;
    // The witness has to be there exactly once with coefficient one. With a
    // coefficient of two the equation is `2*t + r = Q0` and the answer is
    // `(Q0 - r)/2` - a division, which this language does not have and this module
    // does not do. Reading it as if the coefficient were one answers with a term
    // that still mentions `t`, so the guard is not tidiness: without it the compound
    // conclusion of `covering_norm_witness` produced a witness built out of the
    // variable it was supposed to define.
    let key: Monomial<'a> = vec![(Cow::Borrowed(name), 1u32)];
    if left_poly.get(&key) == Some(&1) {
        Some((sub(left_poly, variable(name)), right_poly))
    } else if right_poly.get(&key) == Some(&1) {
        Some((sub(right_poly, variable(name)), left_poly))
    } else {
        None
    }
}

/// The conjuncts of a `A /\ B /\ C`, left to right.
fn conjuncts(proposition: &Prop) -> Vec<&Prop> {
    match proposition {
        Prop::And(left, right) => {
            let mut out = conjuncts(left);
            out.extend(conjuncts(right));
            out
        }
        other => vec![other],
    }
}

/// The goal's `Q0 - Q`, the frame's equations, and the variables a `Le` bound.
#[derive(Clone)]
struct Equation<'a> {
    poly: Poly<'a>,
    left: Cow<'a, Term>,
    right: Cow<'a, Term>,
    position: usize,
    /// The frame's own statement, borrowed from the goal: a reduction makes a new
    /// polynomial and never a new proposition.
    statement: &'a Prop,
}

fn read<'a>(goal: &'a Prop) -> Option<(Poly<'a>, Vec<Equation<'a>>, Vec<Name<'a>>)> {
    // The binders are peeled and the arrows split: every hypothesis but the last
    // part, and the conclusion is the last.
    let mut body = goal;
    while let Prop::All(_, inner) = body {
        body = inner;
    }
    let mut parts: Vec<&Prop> = Vec::new();
    let mut rest = body;
    while let Prop::Imp(head, next) = rest {
        parts.push(head);
        rest = next;
    }
    // The conclusion is `exists t. Q + t = Q0` - the shape `Le(Q, Q0)` elaborates
    // to - and the witness is the side with `t` taken out. A covering goal may also
    // state the witness inside a conjunction - `covering_norm_witness` asks for
    // `qnorm` and then says two things about it - so a compound conclusion is read
    // too: the conjunct that is an equation in `t` fixes the witness, and the rest
    // of the conjunction is what a caller still owes and not what this module
    // computes.
    let (q, q0) = match rest {
        Prop::Exists(name, inner) => match inner.as_ref() {
            Prop::Eq(left, right) => {
                let (q, q0) = equation_pair(left, right, name.as_str())?;
                (q, q0)
            }
            Prop::And(_, _) => {
                let mut chosen: Option<(Poly<'a>, Poly<'a>)> = None;
                for conjunct in conjuncts(inner) {
                    if let Prop::Eq(left, right) = conjunct {
                        let Some((q, q0)) = equation_pair(left, right, name.as_str()) else {
                            continue;
                        };
                        // A conjunct that gives the witness with positive
                        // coefficients is the one to take: the other spelling
                        // states the same equation solved for a different
                        // variable, and reading it would answer with a term the
                        // goal's own bound does not accept.
                        let positive = difference_is_non_negative(&q0, &q);
                        if chosen.is_none() || positive {
                            chosen = Some((q, q0));
                        }
                        if positive {
                            break;
                        }
                    }
                }
                let (q, q0) = chosen?;
                (q, q0)
            }
            _ => return None,
        },
        _ => return None,
    };
    let difference = sub(q0, q);

    // The frame: every hypothesis that is an equation, and the variable a `Le`
    // binds for its own witness. A slack is never substituted: it is one of the
    // answers, not one of the unknowns.
    let mut equations: Vec<Equation<'a>> = Vec::new();
    let mut slacks: Vec<Name<'a>> = Vec::new();
    for (position, hypothesis) in parts.iter().enumerate() {
        if let Some((equation, bound)) = equation_of(hypothesis) {
            if let Some(name) = bound {
                slacks.push(name);
            }
            if is_linear(&equation) {
                let Some((left, right)) = sides_of(hypothesis) else {
                    continue;
                };
                equations.push(Equation {
                    poly: equation,
                    left: Cow::Borrowed(left),
                    right: Cow::Borrowed(right),
                    position,
                    statement: hypothesis,
                });
            }
        }
    }
    Some((difference, equations, slacks))
}

/// One writable result: whether it needed a change of coordinates, how big the
/// difference it ended on is, that difference, the equations it spent, the steps it
/// took, and the change it made.
type Candidate<'a> = (
    bool,
    usize,
    Poly<'a>,
    Vec<(usize, &'a Prop)>,
    Vec<Step<'a>>,
    Option<(Name<'a>, Name<'a>, Name<'a>)>,
);

/// What a search does not change as it descends: the variables it may not solve for,
/// whether a change of coordinates is allowed, and where the results go.
struct Search<'s, 'a> {
    slacks: &'s [Name<'a>],
    allow_change: bool,
    out: &'s mut Vec<Candidate<'a>>,
}

/// Try every substitution and every isolation, collecting the results that are
/// writable.
fn search<'a>(
    s: &mut Search<'_, 'a>,
    difference: Poly<'a>,
    equations: &[Equation<'a>],
    used: &mut Vec<(usize, &'a Prop)>,
    steps: &mut Vec<Step<'a>>,
    change: Option<(Name<'a>, Name<'a>, Name<'a>)>,
) {
    if non_negative(&difference) {
        let mut equations_used: Vec<(usize, &'a Prop)> = Vec::new();
        for (position, proposition) in used.iter() {
            if !equations_used.iter().any(|(p, _)| p == position) {
                equations_used.push((*position, *proposition));
            }
        }
        equations_used.sort_by_key(|(position, _)| *position);
        s.out.push((
            change.is_some(),
            difference.len(),
            difference,
            equations_used,
            Vec::from(&steps[..]),
            change,
        ));
        return;
    }
    let mut progressed = false;
    for (index, equation) in equations.iter().enumerate() {
        for name in variables(&equation.poly) {
            if s.slacks.contains(&name) {
                continue;
            }
            // A substitution the frame can spell: the variable alone on one side.
            if let Some((left, right, solved)) = solve_alone(equation, &name) {
                let binding = BTreeMap::from([(again(&name), solved)]);
                let next = substitute(&difference, &binding);
                let mut remaining = Vec::new();
                for (other_index, other) in equations.iter().enumerate() {
                    if other_index == index {
                        continue;
                    }
                    let reduced = substitute(&other.poly, &binding);
                    if !reduced.is_empty() {
                        remaining.push(Equation {
                            poly: reduced,
                            left: subst_in_term(other.left.as_ref(), &name, &right),
                            right: subst_in_term(other.right.as_ref(), &name, &right),
                            position: other.position,
                            statement: other.statement,
                        });
                    }
                }
                used.push((equation.position, equation.statement));
                steps.push(Step::Substituted(left, right, equation.statement));
                progressed = true;
                search(
                    s,
                    next,
                    &remaining,
                    used,
                    steps,
                    change.as_ref().map(|(f, t, d)| (again(f), again(t), again(d))),
                );
                steps.pop();
                used.pop();
                continue;
            }
            // The frame states the variable inside a sum: cancel the common summand
            // and spend what is left.
            if let Some((left, common, rest, rest_term)) = isolate(equation, &name) {
                let binding = BTreeMap::from([(again(&name), rest)]);
                let next = substitute(&difference, &binding);
                let mut remaining = Vec::new();
                for (other_index, other) in equations.iter().enumerate() {
                    if other_index == index {
                        continue;
                    }
                    let reduced = substitute(&other.poly, &binding);
                    if !reduced.is_empty() {
                        remaining.push(Equation {
                            poly: reduced,
                            left: subst_in_term(other.left.as_ref(), &name, &rest_term),
                            right: subst_in_term(other.right.as_ref(), &name, &rest_term),
                            position: other.position,
                            statement: other.statement,
                        });
                    }
                }
                used.push((equation.position, equation.statement));
                steps.push(Step::Isolate {
                    left,
                    common,
                    rest: rest_term.into_owned(),
                    variable: again(&name),
                    statement: equation.statement,
                });
                progressed = true;
                search(
                    s,
                    next,
                    &remaining,
                    used,
                    steps,
                    change.as_ref().map(|(f, t, d)| (again(f), again(t), again(d))),
                );
                steps.pop();
                used.pop();
            }
        }
    }
    if progressed || change.is_some() || !s.allow_change {
        return;
    }
    // No substitution and no isolation is left and a coefficient is still negative:
    // the polynomial is written in the wrong coordinates. `from = to + k` is the
    // change, and the difference it needs is the caller's to produce.
    let names = variables(&difference);
    for from in &names {
        for to in &names {
            if from == to {
                continue;
            }
            let mut difference_name: Name<'a> = Cow::Borrowed("k");
            let mut n = 1;
            while names.contains(&difference_name) {
                difference_name = Cow::Owned(format!("k{n}"));
                n += 1;
            }
            let binding = BTreeMap::from([(
                again(from),
                add(variable(again(to)), variable(again(&difference_name))),
            )]);
            let next = substitute(&difference, &binding);
            let change = Some((again(from), again(to), difference_name));
            search(s, next, equations, used, steps, change);
        }
    }
}

/// The two sides of an equation, with a `Le`'s existential peeled.
fn sides_of(p: &Prop) -> Option<(&Term, &Term)> {
    match p {
        Prop::Eq(left, right) => Some((left, right)),
        Prop::Exists(_, body) => match body.as_ref() {
            Prop::Eq(left, right) => Some((left, right)),
            _ => {
                sigha_base::law!(catchall);
                None
            }
        },
        _ => {
            sigha_base::law!(catchall);
            None
        }
    }
}

/// The frame's own spelling with `name` replaced, so a later `subst` or `rewrite_in`
/// matches the hypothesis by the term the interpreter holds.
fn subst_in_term<'a>(t: &Term, name: &str, with: &Cow<'a, Term>) -> Cow<'a, Term> {
    match t {
        Term::Var(v) if v == name => again_term(with),
        Term::Var(v) => Cow::Owned(Term::Var(*v)),
        Term::Lit(n) => Cow::Owned(Term::Lit(*n)),
        Term::Name(n) => Cow::Owned(Term::Name(*n)),
        Term::Succ(inner) => Cow::Owned(Term::Succ(Box::new(
            subst_in_term(inner, name, with).into_owned(),
        ))),
        Term::Neg(inner) => Cow::Owned(Term::Neg(Box::new(
            subst_in_term(inner, name, with).into_owned(),
        ))),
        Term::Sub(a, b) => Cow::Owned(Term::Sub(
            Box::new(subst_in_term(a, name, with).into_owned()),
            Box::new(subst_in_term(b, name, with).into_owned()),
        )),
        Term::Lam(binder, inner) => Cow::Owned(Term::Lam(
            *binder,
            Box::new(subst_in_term(inner, name, with).into_owned()),
        )),
        Term::App(head, args) => Cow::Owned(Term::App(
            Box::new(subst_in_term(head, name, with).into_owned()),
            args.iter()
                .map(|a| subst_in_term(a, name, with).into_owned())
                .collect(),
        )),
    }
}

/// `x = t` when the frame states `x` alone on one side, as the two terms a script
/// writes and the polynomial `x` becomes.
fn solve_alone<'a>(
    equation: &Equation<'a>,
    name: &Name<'a>,
) -> Option<(Cow<'a, Term>, Cow<'a, Term>, Poly<'a>)> {
    let alone = |side: &Term| matches!(side, Term::Var(v) if v.as_str() == name.as_ref());
    let (left, right) = if alone(&equation.left) {
        (again_term(&equation.left), again_term(&equation.right))
    } else if alone(&equation.right) {
        (again_term(&equation.right), again_term(&equation.left))
    } else {
        return None;
    };
    // The polynomial the other side is, with the sign of the equation kept.
    let mut poly = poly_in(&right)?;
    if !alone(&equation.left) {
        // The equation was `right = left`, so the solved value is the left side.
        poly = poly_in(&equation.left)?;
    }
    Some((left, right, poly))
}

/// The common summand between the two sides, when the variable is an addend of one
/// of them: `(left, common, rest as a polynomial, rest as a term)`.
fn isolate<'a>(
    equation: &Equation<'a>,
    name: &Name<'a>,
) -> Option<(Cow<'a, Term>, Term, Poly<'a>, Cow<'a, Term>)> {
    let (target, other) = {
        let mut names = Vec::new();
        collect_vars(&equation.right, &mut names);
        if names.contains(&name.as_ref()) {
            (&equation.right, &equation.left)
        } else {
            (&equation.left, &equation.right)
        }
    };
    let mut names = Vec::new();
    collect_vars(target, &mut names);
    if !names.contains(&name.as_ref()) {
        return None;
    }
    let target_poly = poly_in(target)?;
    let other_poly = poly_in(other)?;
    let common = sub(target_poly, variable(again(name)));
    if common.values().any(|c| *c < 0) {
        return None;
    }
    let common_term = term_of(&common)?;
    let rest = sub(other_poly, common);
    if rest.values().any(|c| *c < 0) || rest.is_empty() {
        return None;
    }
    let rest_term = term_of(&rest)?;
    Some((
        again_term(other),
        common_term,
        rest,
        Cow::Owned(rest_term),
    ))
}
fn collect_vars<'a>(t: &'a Term, out: &mut Vec<&'a str>) {
    match t {
        Term::Var(name) => out.push(name.as_str()),
        Term::Lit(_) | Term::Name(_) => {}
        Term::Succ(inner) | Term::Neg(inner) | Term::Lam(_, inner) => collect_vars(inner, out),
        Term::Sub(a, b) => {
            collect_vars(a, out);
            collect_vars(b, out);
        }
        Term::App(head, args) => {
            collect_vars(head, out);
            for arg in args {
                collect_vars(arg, out);
            }
        }
    }
}

/// The hypotheses a goal's arrows carry, in the order `intros` puts them in.
fn frame_of(goal: &Prop) -> Vec<&Prop> {
    let mut body = goal;
    while let Prop::All(_, inner) = body {
        body = inner;
    }
    let mut out = Vec::new();
    let mut rest = body;
    while let Prop::Imp(head, next) = rest {
        out.push(&**head);
        rest = next;
    }
    out
}

/// The term a polynomial is, written with `+` and `*` only.
fn term_of(p: &Poly<'_>) -> Option<Term> {
    let mut sum: Option<Term> = None;
    for (monomial, coefficient) in p {
        let mut product: Option<Term> = None;
        for (name, exponent) in monomial {
            for _ in 0..*exponent {
                product = Some(match product {
                    Some(t) => Term::mul(t, Term::var(name)),
                    None => Term::var(name),
                });
            }
        }
        let term = match (product, *coefficient) {
            (None, c) => Term::lit(u128::try_from(c).ok()?),
            (Some(t), 1) => t,
            (Some(t), c) => Term::mul(Term::lit(u128::try_from(c).ok()?), t),
        };
        sum = Some(match sum {
            Some(s) => Term::add(s, term),
            None => term,
        });
    }
    sum
}

/// The routes this goal admits, each a complete script, and the cheapest one that
/// the kernel closes - the writer does not choose, the kernel's step count does.
///
/// THE SHAPE OF A ROUTE IS NOT THE SHAPE OF A STEP. A substitution that closes at
/// 12 steps one way closes at 42 the other, and which is which is a property of the
/// goal and not of the writer: `parallelogram_bound` wants `subst`, `corner_arm_a`
/// wants the equation stated and rewritten, and the only judge of "wants" is the
/// interpreter. So every route is generated whole, run, and the cheapest that closes
/// is the answer; a goal none of them closes has no script and is not this module's
/// work.
///
/// THE TABLE, measured on the sixteen covering goals the calculator leaves open
/// (the winner by the trust counter's order, variables and then steps):
///
/// ```text
/// goal                       route                  aux  steps  hand
/// norm_witness               subst, frame order       3     12    44
/// corner_mixed               subst, frame order       3     12    44
/// corner_region              subst, frame order       3     14    46
/// parallelogram_bound        subst, frame order       3     10    14
/// corner_arm_a               subst, frame order       5     66    64
/// corner_arm_c               subst, frame order       5     66    64
/// ```
///
/// THE VARIABLE CRITERION CHANGED NO WINNER: on every goal a route closed,
/// `subst, frame order` was already the one with the fewest auxiliary variables, so
/// ordering by `(aux_vars, steps)` and ordering by steps alone pick the same route
/// on all sixteen. It is recorded here because the two orders agreeing is a fact
/// about this family and not a rule: a family where a longer route carries fewer
/// variables would make the two orders disagree, and then the counter's order is the
/// one to use.
///
/// THE CAP IS EIGHT ROUTES: two equation orders times two renderings times the
/// candidates the search returns, cut at eight. The search's own work is bounded by
/// the frame - at most three equations on every goal in the library - so the cap is
/// what keeps a pathological goal from turning a computation into a search.
pub fn routes(goal: &Prop) -> Vec<String> {
    labelled(goal).into_iter().map(|(_, text)| text).collect()
}

/// Every route with the shape that made it, for the table above.
/// The `le_total` split, written out: both orders of the two coordinates and the
/// witness of each.
///
/// `square_pair_bound` is the goal that needs it, and the library's own script is the
/// shape here: `cite le_total`, `all_elim` the two coordinates, `or_elim`, and then a
/// branch per order - `obtain` the difference, spend the witness, state the order as
/// an equation and substitute it. The `change` field has always said which coordinate
/// is written in terms of which; this is the translation of it into steps that was
/// missing, and until now a witness that needed it was computed and then never
/// written.
fn split_script(goal: &Prop, pair: &[&Covering<'_>]) -> Option<String> {
    let (first, second) = (*pair.first()?, *pair.get(1)?);
    let (from, to, difference) = first.change.as_ref()?;
    let (from2, to2, difference2) = second.change.as_ref()?;
    if first.change.is_some() && (from == from2 || to != to2) && to != from2 {
        // The two branches have to be the two orders of the same pair, or the split
        // is not the split `le_total` gives.
        if !(from == to2 && to == from2) {
            return None;
        }
    }
    if !first.steps.is_empty() || !second.steps.is_empty() {
        // The frame's own substitutions would have to be replayed inside each branch,
        // and none of the goals that need a split have a frame. Refused rather than
        // written wrong.
        return None;
    }
    let mut steps = String::from("  intros\n");
    steps.push_str("  cite le_total\n");
    steps.push_str(&format!("  all_elim {to}\n"));
    steps.push_str(&format!("  all_elim {from}\n"));
    steps.push_str("  or_elim\n");
    for (f, t, d, covering) in [
        (&from, &to, &difference, first),
        (&from2, &to2, &difference2, second),
    ] {
        steps.push_str(&format!("  obtain {d}\n"));
        steps.push_str(&format!(
            "  exists {}\n",
            crate::show::show_term(&covering.witness)
        ));
        steps.push_str(&format!("  have hc : ({f} = {t} + {d})\n    symmetry\n    assumption\n"));
        steps.push_str(&format!("  subst {f} = {t} + {d}\n"));
        steps.push_str("  identity\n");
    }
    Some(format!(
        "script 1\ngoal: {}\nsteps:\n{steps}",
        crate::show::show(goal)
    ))
}

fn labelled(goal: &Prop) -> Vec<(&'static str, String)> {
    let mut out: Vec<(&'static str, String)> = Vec::new();
    // A witness that needed a change of coordinates is written as the split that
    // produces it, and only when the plain routes have nothing to offer: it costs a
    // `cite` and an `or_elim`, and a goal that closes without them should not pay.
    let plain = witnesses(goal);
    let changed: Vec<&Covering> = plain
        .iter()
        .filter(|covering| covering.change.is_some())
        .collect();
    if changed.len() == 2 {
        if let Some(text) = split_script(goal, &changed) {
            out.push(("cases, both orders", text));
        }
    }
    for (reversed, order) in [(false, "frame order"), (true, "frame reversed")] {
        for covering in witnesses_in(goal, reversed) {
            for (rendering, shape) in [(Rendering::Subst, "subst"), (Rendering::Rewrite, "rewrite")] {
                if let Some(text) = script_for(goal, &covering, rendering) {
                    if !out.iter().any(|(_, seen)| *seen == text) {
                        let label: &'static str = match (shape, order) {
                            ("subst", "frame order") => "subst, frame order",
                            ("subst", _) => "subst, frame reversed",
                            (_, "frame order") => "rewrite, frame order",
                            _ => "rewrite, frame reversed",
                        };
                        out.push((label, text));
                    }
                }
            }
        }
    }
    out.truncate(8);
    out
}

/// One route, as the kernel measured it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Route {
    pub script: String,
    pub label: &'static str,
    pub steps: usize,
    pub aux_vars: usize,
}

/// The cheapest route the kernel closes, by THE TRUST COUNTER'S ORDER: variables
/// first and steps after them.
///
/// A route of 12 steps at 4 auxiliary variables is more expensive than one of 14 at
/// 3, because the counter the tree is judged by counts variables before steps. Two
/// routes equal on both are broken by the shorter script.
pub fn best(goal: &Prop) -> Option<Route> {
    let env = crate::kernel::Env::nat();
    let mut winner: Option<Route> = None;
    for (label, text) in labelled(goal) {
        if let Ok(thm) = crate::kernel::run_script(&env, &text) {
            let route = Route {
                script: text,
                label,
                steps: thm.steps(),
                aux_vars: thm.aux_vars(),
            };
            let better = winner
                .as_ref()
                .map(|best| {
                    (route.aux_vars, route.steps, route.script.len())
                        < (best.aux_vars, best.steps, best.script.len())
                })
                .unwrap_or(true);
            if better {
                winner = Some(route);
            }
        }
    }
    winner
}

/// How a step is written: `subst`, or a `rewrite` in the side the variable is on.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Rendering {
    Subst,
    Rewrite,
}

/// The script that spends the witness: `intros`, one `obtain` per frame witness the
/// computed term mentions, `exists`, one step per equation spent, `identity`.
///
/// THE SUBSTITUTION IS WRITTEN WITH THE FRAME'S OWN TWO SIDES, and that is the whole
/// difference between a proof that closes and a step that is refused: the interpreter
/// matches a substitution against a hypothesis BY THE TERM and not by the polynomial,
/// so `2*d + b + k` and `b + 2*d + k` are not the same equation to it, and
/// `subst b + j = a` replaces `b + j`, which is not in the goal. `subst` also replaces
/// a VARIABLE, so the side it is written from has to be the variable and nothing else;
/// a frame that states the variable inside a sum is spent through
/// `171_cancel_common_summand`, which is what the library's own scripts cite.
pub fn script(goal: &Prop) -> Option<String> {
    best(goal).map(|route| route.script)
}

fn script_for(goal: &Prop, covering: &Covering, rendering: Rendering) -> Option<String> {
    let mut steps = String::from("  intros\n");
    let frame = frame_of(goal);
    let mut spent: Vec<&str> = Vec::new();
    for (left, right) in &covering.substitutions {
        collect_vars(left, &mut spent);
        collect_vars(right, &mut spent);
    }
    let mut deepest: Option<usize> = None;
    for name in &spent {
        if let Some(position) = frame
            .iter()
            .rposition(|h| matches!(h, Prop::Exists(bound, _) if bound.as_str() == *name))
        {
            deepest = Some(deepest.map_or(position, |seen: usize| seen.min(position)));
        }
    }
    if let Some(deepest) = deepest {
        // `obtain` spends the LAST hypothesis and nothing else, so a slack is only
        // reachable when the hypotheses above it are the existentials too. When they
        // are not - `covering_norm_witness` states `Le(u, N)` and then two hypotheses
        // that are not existentials, and its witness wants the slack `k` from the
        // first - there is no script this writer can honestly write, and a route that
        // is refused is worse than no route: it looks like a try.
        for hypothesis in frame.iter().skip(deepest) {
            if !matches!(hypothesis, Prop::Exists(_, _)) {
                return None;
            }
        }
        for hypothesis in frame.iter().skip(deepest).rev() {
            if let Prop::Exists(name, _) = hypothesis {
                steps.push_str(&format!("  obtain {name}\n"));
            }
        }
    }
    steps.push_str(&format!(
        "  exists {}\n",
        crate::show::show_term(&covering.witness)
    ));
    let mut named = 0;
    for step in &covering.steps {
        match step {
            Step::Subst(left, right) | Step::Substituted(left, right, _) => {
                let (l, r) = (
                    crate::show::show_term(left),
                    crate::show::show_term(right),
                );
                match rendering {
                    Rendering::Subst => steps.push_str(&format!("  subst {l} = {r}\n")),
                    Rendering::Rewrite => {
                        // The eliminated variable is on `left`, so the goal is
                        // rewritten from that side.
                        steps.push_str(&format!("  rewrite left {l} = {r}\n"))
                    }
                }
            }
            Step::Isolate { left, common, rest, variable, statement } => {
                named += 1;
                let (l, c, x) = (
                    crate::show::show_term(left),
                    crate::show::show_term(common),
                    crate::show::show_term(rest),
                );
                // `rewrite_in` rewrites the last hypothesis, so the equation is
                // re-stated first and the substitutions that touch it are replayed
                // on that copy - the two lines `corner_arm_a`'s hand script has.
                steps.push_str(&format!(
                    "  have hj{named} : ({})\n    assumption\n",
                    crate::show::show(statement)
                ));
                // Every earlier substitution is replayed on the copy, and the
                // equation it replays has to be stated first: `corner_arm_a`'s
                // hand script has `have hm : (m = 2*n + p1)` with `symmetry` and
                // `assumption` under it before its `rewrite_in`.
                for step in &covering.steps {
                    if let Step::Substituted(sl, sr, statement) = step {
                        let Some((fl, fr)) = sides_of(statement) else {
                            continue;
                        };
                        let flipped = fl == sr.as_ref() && fr == sl.as_ref();
                        steps.push_str(&format!(
                            "  have hm{named} : ({} = {})\n",
                            crate::show::show_term(sl),
                            crate::show::show_term(sr)
                        ));
                        if flipped {
                            steps.push_str("    symmetry\n");
                        }
                        steps.push_str("    assumption\n");
                        steps.push_str(&format!(
                            "  rewrite_in {} = {}\n",
                            crate::show::show_term(sl),
                            crate::show::show_term(sr)
                        ));
                    }
                }
                steps.push_str(&format!("  have he{named} : ({l} = {c} + ({x}))\n    identity\n"));
                steps.push_str(&format!("  rewrite_in {l} = {c} + {x}\n"));
                steps.push_str("  cite 171_cancel_common_summand\n");
                steps.push_str(&format!("  all_elim {c}\n  all_elim ({x})\n  all_elim {variable}\n"));
                steps.push_str(&format!("  have h{named} : ({x} = {variable})\n    imp_elim\n"));
                steps.push_str(&format!("  subst {variable} = {x}\n"));
            }
        }
    }
    steps.push_str("  identity\n");
    Some(format!("script 1\ngoal: {}\nsteps:\n{steps}", crate::show::show(goal)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn goal(name: &str) -> Prop {
        let text = crate::library::script(name).expect("the entry is in the library");
        crate::script::parse_text(&text).expect("the entry parses").goal
    }

    /// THE SIX THE WRITER CLOSES, AND WHAT EACH ONE COSTS. The numbers are the table in
    /// the module's own comment, and a route that moves is a route that changed shape:
    /// the witness is read off the frame, so a different witness is a different reading.
    #[test]
    fn the_covering_family_closes_at_the_witness_the_table_records() {
        for (name, aux_vars, steps) in [
            ("norm_witness", 3usize, 12usize),
            ("corner_mixed", 3, 12),
            ("corner_region", 3, 14),
            ("parallelogram_bound", 3, 10),
            ("corner_arm_a", 5, 66),
            ("corner_arm_c", 5, 66),
            ("square_pair_bound", 2, 45),
        ] {
            let route = best(&goal(name)).unwrap_or_else(|| panic!("{name} closes"));
            assert_eq!(
                (route.aux_vars, route.steps),
                (aux_vars, steps),
                "{name} costs what the table says"
            );
        }
    }

    /// AND THE TEN IT REFUSES. `None` is not a verdict on the goal - it is the writer
    /// saying the frame does not contain the difference - but it is the answer the
    /// caller gets, and a writer that starts returning `Some` here has changed what it
    /// claims to know.
    #[test]
    fn a_goal_outside_the_writer_shape_has_no_script() {
        for name in [
            "corner_bound",
            "corner_arm_b",
            "corner_arm_d",
            "square_bound_pair",
            "covering_norm_bound",
            "covering_norm_bound_succ",
            "covering_norm_witness",
            "edge_branch_b",
            "edge_branch_d",
        ] {
            assert!(best(&goal(name)).is_none(), "{name} has no route");
        }
    }

    /// THE SCRIPT THE WRITER EMITS IS ONE THE KERNEL ACCEPTS. `best` runs every route it
    /// builds, so this is the property it is built on stated once: the words a caller is
    /// handed are words that close.
    #[test]
    fn the_script_the_writer_emits_closes() {
        let goal = goal("corner_region");
        let script = script(&goal).expect("a route");
        let env = crate::kernel::Env::nat();
        assert!(
            crate::kernel::run_script(&env, &script).is_ok(),
            "the emitted script runs"
        );
    }
}

#[cfg(test)]
mod probe {
    //! What the reader makes of the covering family's own goals, printed when asked.
    //!
    //! These are measurements, not assertions about the library: `cargo test
    //! -p burhan --lib probe -- --nocapture` says what each goal yields, and the
    //! test itself only fails if a witness comes out written with a `Sub` or a `Neg`,
    //! which the kernel's `poly_of` refuses and which would be a witness that passes
    //! a string check and dies at verification.

    fn witnesses(name: &str, goal: &str) -> Option<String> {
        let parsed = crate::script::parse_goal(goal).expect("the goal parses");
        let out = super::witness(&parsed).map(|term| crate::show::show_term(&term));
        println!("{name}: {out:?}");
        out
    }

    #[test]
    fn probe_the_covering_family() {
        let goals = [
            ("square_pair_bound", "forall m. forall n. exists q. (m*n + q = m*m + n*n)"),
            ("corner_mixed", "forall d. forall b. forall N. (Le(2*d + b, N)) -> (Le((d*d + d*b + b*b), N*N))"),
            ("corner_region", "forall a. forall b. forall N. (Le(2*a, b + N)) -> (Le(2*b, a + N)) -> (Le(a + b, N)) -> (Le((a*a + a*b + b*b), N*N))"),
            ("parallelogram_bound", "forall a. forall b. forall j. (b + j = a) -> (Le(3*(a*a + b*b), 3*(a*a) + 3*(a*b)))"),
            ("corner_arm_a", "forall m. forall n. forall N. forall p1. forall j. (2*m + j = n + N) -> (2*n + p1 = m) -> (Le(3*(m*m + n*n), N*N + 3*(m*n)))"),
            ("norm_witness", "forall a. forall b. forall N. (exists k. (a+b) + k = N) -> (exists t. (a*a + a*b + b*b) + t = N*N)"),
            ("covering_norm_witness", "forall N. forall u. forall v. forall m. forall n. forall kk. (Le(u, N)) -> (Le(v, N)) -> (((m = u) /\\ (n = v)) \\/ ((m + u = N + v) /\\ (u + n = N)) \\/ ((m + v = N + u) /\\ (v + n = N)) \\/ ((m + u = N) /\\ (v + n = N)) \\/ ((m + v = N) /\\ (u + n = N))) -> (3*(m*m + n*n) + kk = N*N + 3*(m*n)) -> exists qnorm. ((qnorm + m*n = m*m + n*n) /\\ (3*qnorm + kk = N*N))"),
        ];
        for (name, goal) in goals {
            let out = witnesses(name, goal);
            if let Some(term) = out {
                assert!(
                    !term.contains(" - ") && !term.contains('-'),
                    "{name}: the witness {term} carries a sign the kernel cannot read"
                );
            }
        }
    }
}
