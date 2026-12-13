//! The ring normaliser: two terms that are the same polynomial, and a proof of
//! it that nobody wrote.
//!
//! `ring_nf(left, right)` answers with a `Thm` when the two sides are equal in
//! the free commutative semiring on their atoms - `+` and `*` over variables -
//! and with a `Refusal` when they are not. Nothing here is a new rule: every
//! step is `add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`, `distrib` or
//! `distrib_right` at the terms the step is about, lifted to the whole term by
//! `add_congr` and `mul_congr`. The theorem it returns carries no hypothesis,
//! because there is no hypothesis in it to discharge.
//!
//! The normal form is one canonical sum of canonical products: a product's
//! factors in key order, the products in key order, added right to left. Two
//! sides with the same normal form are the same polynomial, and the proof is
//! the two expansions joined at the middle - one `trans` when the expansions
//! already agree, which is the case for the identities this crate proves.
//!
//! Where a side has to be moved, it is moved as little as possible. The
//! expansion keeps the order the term's own structure gives it, so a pair of
//! sides that expand to the same list in the same order costs no reordering at
//! all; otherwise the side with fewer inversions is the one that moves, one
//! adjacent exchange at a time. Sorting both sides and comparing afterwards is
//! the obvious way and it was the expensive one: on the Karatsuba identity the
//! two expansions already agree, and the two sorts that used to run after them
//! were 15,932 of the 23,449 steps.
//!
//! What it does not reach, measured on the identity the Euclidean lane wants
//! next (`N(x*y) = N(x)*N(y)`, eight coordinates, degree four a side): the two
//! sides are the same 224 monomials, so the normal form decides it, and the proof
//! is still out of reach - 8,014 adjacent exchanges for the reordering alone,
//! about 810,000 kernel applications before the expansions are counted, and the
//! builder runs out of memory before the kernel sees it. The monomial bound is not
//! what stops it: `MONOMIAL_LIMIT` is 128 and the count is 224, and a caller who
//! raises the bound meets the memory instead. What stops it is the shape of the
//! proof, which re-copies the whole 224-summand term at every `trans`, so the cost
//! is quadratic in the monomial count. `estimate` refuses that size by number now,
//! instead of letting the OS kill the builder with no message.
//!
//! The rewrite search in `prove` is not the cheap alternative on terms this size,
//! and it is not hopeless either: it works below a size threshold that is a
//! function of the term, not of depth or budget. On the real coordinate of the
//! associativity identity in Z[w] - 12 variables, degree 3 - it finds a chain at
//! depth 8 and budget 4,000 in about 3 s, for 131,253 kernel steps; on the
//! imaginary coordinate of the same identity it is killed on memory at three
//! settings, including depth 4 and budget 600. This module's own measurements are
//! above that threshold: `karatsuba_omega` at 130 nodes was killed at depth 2 and
//! budget 200, and the eight-variable norm identity never returns. Try the search
//! on a specific goal before declaring it hopeless, and measure the failure.
//!
//! The two mechanisms are calibrated by different numbers, and mixing them up is
//! how the wrong constant gets written down. **The normaliser's frontier scales
//! with monomials** - `estimate` counts them, and 20 monomials a side is 15,257
//! steps while 224 a side is over the budget. **The search's scales with summands
//! per side**: on one identity the coordinate whose sides are four summands wide
//! closes in about 3 s at depth 8 and budget 4,000, and the coordinate whose sides
//! are six summands wide hangs for 110 s at four different depth and budget
//! settings, in the composite term and in the abstract one. Depth and budget are
//! the controlling number for neither of them.
//!
//! A proof linear in the term needs one of two things, and neither is a bigger
//! constant. Either a `Thm` whose premise can be shared instead of copied - the
//! kernel counts rule applications, so sharing changes the memory and not the
//! steps this crate reports - or a proof shape that never rebuilds the whole sum:
//! a permutation lemma stated once at a list and applied, or a coordinate-wise
//! proof of the kind the Euclidean lane already uses, where every `sum_equal` is
//! small. Start from the measurement and not the idea: 8,014 exchanges, over a
//! term 224 summands wide.
//!
//! The fragment is the soundness argument, not a convenience. Inside it two
//! sides are equal exactly when their normal forms are, so two different normal
//! forms are a refutation. A numeral is outside it: `2 * a` and `a + a` are
//! equal in the naturals and have different normal forms here, because a
//! coefficient is not a monomial. So a term with an atom in it is refused as
//! `NotProved` and never as `Refuted`.

use crate::kernel::{Error, Expr, Prop, Thm};
use crate::peano;
use crate::prove::{key, lift, Dir};
use crate::recorder;

/// How many monomials an expansion may produce before the normaliser gives up,
/// unless the caller says otherwise.
///
/// The bound is not part of the normal form and not part of the soundness
/// argument: it is the point where the proof the kernel would have to check
/// stops being worth building behind the caller's back. It used to be 64, which
/// is `(a+b+c)*(a+b+c)` and change, and it bound on an identity this tree wants:
/// the norm's multiplicativity in eight coordinates is 72 monomials on one side
/// before any product of them is written down.
///
/// 128 is where the measurement puts it, not where the arithmetic does. One side
/// of that identity is 72 monomials and its normal form takes 0.23 s; the whole
/// identity is 224 a side and 8,014 exchanges, about a million kernel
/// applications, and the builder is killed on memory before the kernel sees it.
/// A bound is a promise about what this module will spend on the caller's behalf,
/// so the default is under the size that stops returning. A caller that knows
/// what it is asking for says so with `ring_nf_within`, and a refusal names the
/// count it reached, so the number to ask for is not a guess.
pub const MONOMIAL_LIMIT: usize = 128;

/// Why `ring_nf` did not hand back a proof.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Refusal {
    /// The two sides are different polynomials and both are inside the fragment,
    /// so this is a disproof: no rearrangement of `+` and `*` makes them one.
    Refuted { left: Box<Expr>, right: Box<Expr> },
    /// The two normal forms differ and at least one side carries an atom - a
    /// numeral, a successor, an application - where the normal form decides
    /// nothing. A refusal to prove, not a disproof.
    NotProved { left: Box<Expr>, right: Box<Expr> },
    /// A side is nested deeper than the expansion will recurse: the term's own
    /// depth, which is the stack the proof builder would need. Refused before
    /// the expansion starts, so the failure is a number and not an abort.
    TooDeep { depth: usize, limit: usize },
    /// The identity is past the size this module will build behind the caller's
    /// back. `monomials` is how many the larger side expands to and `steps` is
    /// the kernel steps the proof is estimated to cost; both are read off the
    /// terms before a single step is built, so the refusal costs nothing.
    TooBig { monomials: usize, steps: usize },
    /// The two sides are the same polynomial and the proof could not be built.
    /// A bug in this module, not a verdict about the terms.
    Broken(&'static str),
}

impl Refusal {
    /// The two normal forms, when the refusal carries them.
    pub fn normal_forms(&self) -> Option<(&Expr, &Expr)> {
        match self {
            Refusal::Refuted { left, right } | Refusal::NotProved { left, right } => {
                Some((left.as_ref(), right.as_ref()))
            }
            _ => {
                sigha_base::law!(catchall);
                None
            }
        }
    }

    /// Whether the refusal is a disproof rather than a failure to prove.
    pub fn refutes(&self) -> bool {
        matches!(self, Refusal::Refuted { .. })
    }
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Refusal::Refuted { left, right } => {
                write!(
                    f,
                    "refuted: {} is not {}",
                    peano::show_term(left),
                    peano::show_term(right)
                )
            }
            Refusal::NotProved { left, right } => write!(
                f,
                "not proved: the normal forms differ, {} and {}, and an atom on one side means that is not a disproof",
                peano::show_term(left),
                peano::show_term(right)
            ),
            Refusal::TooDeep { depth, limit } => {
                write!(f, "too deep: {depth} levels, the limit is {limit}")
            }
            Refusal::TooBig { monomials, steps } => write!(
                f,
                "too big: {monomials} monomials on a side, about {steps} kernel steps at worst"
            ),
            Refusal::Broken(why) => write!(f, "broken: {why}"),
        }
    }
}

/// `left = right` when the two sides are the same polynomial.
///
/// The proof is built from the kernel's own arithmetic laws and carries no
/// hypothesis; a pair of sides that are not the same polynomial is a `Refusal`
/// that says which, with both normal forms.
pub fn ring_nf(left: &Expr, right: &Expr) -> Result<Thm, Refusal> {
    ring_nf_within(left, right, MONOMIAL_LIMIT)
}

/// `ring_nf` under a monomial bound the caller chooses.
///
/// The bound is the only thing here that is not mathematics: a proof over a
/// hundred thousand monomials is a proof the kernel checks and nobody reads, so
/// the caller that needs one asks for it by number.
pub fn ring_nf_within(left: &Expr, right: &Expr, limit: usize) -> Result<Thm, Refusal> {
    // The size is read off the term before a single proof step is built, so the
    // refusal costs nothing and names the number the caller has to ask for.
    for side in [left, right] {
        let levels = depth(side);
        if levels > MAX_DEPTH {
            return Err(Refusal::TooDeep { depth: levels, limit: MAX_DEPTH });
        }
    }
    let estimate = estimate(left, right);
    if estimate.monomials > limit || estimate.steps > PROOF_BUDGET {
        return Err(Refusal::TooBig { monomials: estimate.monomials, steps: estimate.steps });
    }
    let (left_monomials, left_proof) = expand(left, limit).map_err(as_refusal)?;
    let (right_monomials, right_proof) = expand(right, limit).map_err(as_refusal)?;
    let left_keys: Vec<String> = left_monomials.iter().map(|m| canonical_key(m)).collect();
    let right_keys: Vec<String> = right_monomials.iter().map(|m| canonical_key(m)).collect();
    if !same_multiset(&left_keys, &right_keys) {
        let left_form = normal_form_within(left, limit)?;
        let right_form = normal_form_within(right, limit)?;
        return Err(if in_fragment(left) && in_fragment(right) {
            Refusal::Refuted { left: Box::new(left_form), right: Box::new(right_form) }
        } else {
            Refusal::NotProved { left: Box::new(left_form), right: Box::new(right_form) }
        });
    }
    // The same polynomial. Each side moves into the other's order, and the side
    // that needs fewer adjacent exchanges is the one that moves: the exchange is
    // what costs, so the direction is chosen by counting them.
    let right_into_left =
        permutation_of(&left_keys, &right_keys).ok_or(Refusal::Broken("no permutation"))?;
    let left_into_right =
        permutation_of(&right_keys, &left_keys).ok_or(Refusal::Broken("no permutation"))?;
    let one_side = if inversions(&right_into_left) <= inversions(&left_into_right) {
        let moved = reorder_into(&left_monomials, &right_monomials, right_proof.clone())
            .map_err(as_refusal)?;
        recorder::trans(&left_proof, &recorder::sym(&moved).map_err(as_refusal)?)
            .map_err(as_refusal)?
    } else {
        let moved = reorder_into(&right_monomials, &left_monomials, left_proof.clone())
            .map_err(as_refusal)?;
        recorder::trans(&moved, &recorder::sym(&right_proof).map_err(as_refusal)?)
            .map_err(as_refusal)?
    };
    // The other way to close the same identity: sort both sides into the
    // canonical order and join them there. It moves more and it costs more on a
    // long list, and on a list of three or four summands it can cost less,
    // because the exchanges it needs are the ones with nothing after them. Both
    // proofs are built and the cheaper one is the one that leaves this function:
    // a normaliser that is faster on the big identity and slower on the small one
    // has moved a number backwards, and a number that can move backwards is not
    // a measurement.
    let both_sides = sorted_both(&left_monomials, left_proof, &right_monomials, right_proof)
        .map_err(as_refusal)?;
    let theorem = if both_sides.steps() < one_side.steps() { both_sides } else { one_side };
    if *theorem.concl() != Prop::Eq(left.clone(), right.clone()) {
        return Err(Refusal::Broken("the proof does not conclude the goal it was given"));
    }
    Ok(theorem)
}

/// `left = right` when the two sides are the same sum, as a kernel `Error`.
///
/// This is what the order on the integers needs: `<=` is written as an equation
/// between two sums, so a proof about it has to move summands around.
pub(crate) fn same_sum(left: &Expr, right: &Expr) -> Result<Thm, Error> {
    match ring_nf(left, right) {
        Ok(theorem) if theorem.hyps().is_empty() => Ok(theorem),
        Ok(_) => Err(Error::Mismatch(
            "sum_equal: the proof carries a hypothesis it did not use",
        )),
        Err(_) => Err(Error::Mismatch(
            "sum_equal: the two sides are not the same sum",
        )),
    }
}

/// The canonical form of a term: its monomials' products in key order, added in
/// key order.
pub fn normal_form(term: &Expr) -> Result<Expr, Refusal> {
    normal_form_within(term, MONOMIAL_LIMIT)
}

/// `normal_form` under a monomial bound the caller chooses.
pub fn normal_form_within(term: &Expr, limit: usize) -> Result<Expr, Refusal> {
    let levels = depth(term);
    if levels > MAX_DEPTH {
        return Err(Refusal::TooDeep { depth: levels, limit: MAX_DEPTH });
    }
    let count = count_monomials(term);
    if count > limit {
        return Err(Refusal::TooBig { monomials: count, steps: count.saturating_mul(1_000) });
    }
    let (monomials, _) = expand(term, limit).map_err(as_refusal)?;
    let mut terms: Vec<Expr> = monomials.iter().map(|m| canonical_product(m)).collect();
    terms.sort_by_key(key);
    nest(&terms).ok_or(Refusal::Broken("an empty normal form"))
}

pub use partition_proof::same_sum_by_partitions;

pub fn derived() -> Result<Vec<(&'static str, Thm)>, Error> {
    use partition_proof::*;
    Ok(vec![("omega_norm_multiplicative", omega_norm_multiplicative()?)])
}

mod partition_proof {
    use super::*;
    /// Prove the same polynomial equation through checked term-list partitions.
    /// Unlike `ring_nf`, this route does not sort the whole expansion by adjacent
    /// exchanges. It is opt-in: the recorded proof-artifact route remains unchanged.
    pub fn same_sum_by_partitions(left: &Expr, right: &Expr) -> Result<Thm, Error> {
        use crate::kernel::{refl, sym, trans};
        if depth(left).max(depth(right)) > MAX_DEPTH {
            return Err(Error::Shape("ring: partition input exceeds depth limit"));
        }
        if estimate(left, right).monomials > MONOMIAL_LIMIT {
            return Err(Error::Shape("ring: partition input exceeds monomial limit"));
        }
        let (l, lp) = expand(left, MONOMIAL_LIMIT)?;
        let (r, rp) = expand(right, MONOMIAL_LIMIT)?;
        let lk: Vec<_> = l.iter().map(|m| canonical_key(m)).collect();
        let rk: Vec<_> = r.iter().map(|m| canonical_key(m)).collect();
        let order = permutation_of(&rk, &lk).ok_or(Error::Mismatch(
            "ring: the partitions have different monomials",
        ))?;
        let mut rank = vec![0; order.len()];
        for (target, source) in order.into_iter().enumerate() {
            rank[source] = target;
        }
        let lt = mono_terms(&l)?;
        let rt = mono_terms(&r)?;
        let lz = add_terminal_zero(&lt)?;
        let rz = add_terminal_zero(&rt)?;
        let partition = crate::finite_sum::Partition::checked()?;
        let le = rank.into_iter().zip(lt).collect::<Vec<_>>();
        let re = rt.into_iter().enumerate().collect::<Vec<_>>();
        let middle = if le == re {
            let Prop::Eq(_, sum) = lz.concl() else {
                return Err(Error::Shape(
                    "ring: zero insertion does not conclude an equation",
                ));
            };
            refl(sum)?
        } else {
            partitioned_sum_at(&partition, &le, &re, 0..re.len())?
        };
        let proof = trans(&trans(&lp, &lz)?, &middle)?;
        let proof = trans(&proof, &sym(&trans(&rp, &rz)?)?)?;
        if proof.steps() > PROOF_BUDGET {
            return Err(Error::Shape(
                "ring: checked partition proof exceeded the proof budget",
            ));
        }
        Ok(proof)
    }

    type Factors = Vec<Vec<Expr>>;

    // Split the outer sum, not a product. Each arithmetic expansion uses the
    // ordinary monomial limit; the outer proofs only re-associate sums.
    pub fn expand_chunks(term: &Expr) -> Result<(Factors, Thm), Error> {
        if count_monomials(term) <= MONOMIAL_LIMIT {
            return expand(term, MONOMIAL_LIMIT);
        }
        let Expr::Add(l, r) = term else {
            return Err(Error::Shape(
                "ring: large stage is not a sum of bounded products",
            ));
        };
        let (mut a, ap) = expand_chunks(l)?;
        let (b, bp) = expand_chunks(r)?;
        let join = append(&mono_terms(&a)?, &mono_terms(&b)?)?;
        let t = crate::kernel::trans(&crate::kernel::add_congr(&ap, &bp)?, &join)?;
        a.extend(b);
        Ok((a, t))
    }

    pub fn partition_flat_sums(l: &[Vec<Expr>], r: &[Vec<Expr>]) -> Result<Thm, Error> {
        let lk: Vec<_> = l.iter().map(|m| canonical_key(m)).collect();
        let rk: Vec<_> = r.iter().map(|m| canonical_key(m)).collect();
        let order = permutation_of(&rk, &lk).ok_or(Error::Mismatch(
            "ring: the partitions have different monomials",
        ))?;
        let mut rank = vec![0; order.len()];
        for (target, source) in order.into_iter().enumerate() {
            rank[source] = target;
        }
        let partition = crate::finite_sum::Partition::checked()?;
        let le = rank.into_iter().zip(mono_terms(l)?).collect::<Vec<_>>();
        let re = mono_terms(r)?.into_iter().enumerate().collect::<Vec<_>>();
        partitioned_sum_at(&partition, &le, &re, 0..re.len())
    }

    const VARS: [&str; 8] = ["a1", "a2", "b1", "b2", "c1", "c2", "d1", "d2"];

    pub fn close_stage(mut stage: Thm) -> Result<Thm, Error> {
        if !stage.hyps().is_empty() {
            return Err(Error::Mismatch("ring: norm stage has assumptions"));
        }
        for name in VARS.iter().rev() {
            stage = crate::kernel::all_intro(name, &stage)?;
        }
        if stage.steps() > PROOF_BUDGET {
            return Err(Error::Shape("ring: norm stage exceeded proof budget"));
        }
        Ok(stage)
    }

    pub fn open_stage(mut t: Thm) -> Result<Thm, Error> {
        for name in VARS {
            t = crate::kernel::all_elim(&t, &Expr::var(name))?;
        }
        Ok(t)
    }

    // Same natural cross-sum as the direct normalizer's 224-monomial refusal.
    type NormProducts = ((Expr, Expr), (Expr, Expr));

    fn omega_norm_terms() -> NormProducts {
        let [a1, a2, b1, b2, c1, c2, d1, d2] = VARS.map(Expr::var);
        let p = |x: &Expr, y: &Expr| x.clone() * y.clone();
        let (nx, ny) = crate::z::norm_coordinates(&a1, &a2, &b1, &b2);
        let (mx, my) = crate::z::norm_coordinates(&c1, &c2, &d1, &d2);
        let px = p(&nx, &mx) + p(&ny, &my);
        let py = p(&nx, &my) + p(&ny, &mx);
        let re1 = p(&a1, &c1) + p(&a2, &c2) + p(&b1, &d2) + p(&b2, &d1);
        let re2 = p(&a1, &c2) + p(&a2, &c1) + p(&b1, &d1) + p(&b2, &d2);
        let im1 = p(&a1, &d1) + p(&a2, &d2) + p(&b1, &c1) + p(&b2, &c2) + p(&b1, &d2) + p(&b2, &d1);
        let im2 = p(&a1, &d2) + p(&a2, &d1) + p(&b1, &c2) + p(&b2, &c1) + p(&b1, &d1) + p(&b2, &d2);
        (crate::z::norm_coordinates(&re1, &re2, &im1, &im2), (px, py))
    }

    fn flat_input(term: &Expr) -> Factors {
        match term {
            Expr::Add(l, r) => flat_input(l).into_iter().chain(flat_input(r)).collect(),
            Expr::Mul(l, r) => {
                let r = flat_input(r);
                flat_input(l)
                    .into_iter()
                    .flat_map(|a| r.iter().map(move |b| a.iter().chain(b).cloned().collect()))
                    .collect()
            }
            t => vec![vec![t.clone()]],
        }
    }

    pub fn omega_norm_expand_left(terms: &NormProducts) -> Result<Thm, Error> {
        let ((a, _), (_, d)) = terms;
        let (terms, proof) = expand_chunks(&(a.clone() + d.clone()))?;
        let proof = close_stage(crate::kernel::trans(
            &proof,
            &add_terminal_zero(&mono_terms(&terms)?)?,
        )?)?;
        Ok(proof)
    }

    pub fn omega_norm_match_expansions(terms: &NormProducts) -> Result<Thm, Error> {
        let ((a, b), (c, d)) = terms;
        let proof = close_stage(partition_flat_sums(
            &flat_input(&(a.clone() + d.clone())),
            &flat_input(&(c.clone() + b.clone())),
        )?)?;
        Ok(proof)
    }

    pub fn omega_norm_expand_right(terms: &NormProducts) -> Result<Thm, Error> {
        static CHECKED: std::sync::OnceLock<Thm> = std::sync::OnceLock::new();
        if let Some(proof) = CHECKED.get() {
            return Ok(proof.clone());
        }
        let ((_, b), (c, _)) = terms;
        let (terms, proof) = expand_chunks(&(c.clone() + b.clone()))?;
        let proof = close_stage(crate::kernel::sym(&crate::kernel::trans(
            &proof,
            &add_terminal_zero(&mono_terms(&terms)?)?,
        )?)?)?;
        Ok(proof)
    }

    pub fn omega_norm_multiplicative() -> Result<Thm, Error> {
        // Only the final theorem is memoized, not helpers with input parameters.
        static CHECKED: std::sync::OnceLock<Thm> = std::sync::OnceLock::new();
        if let Some(theorem) = CHECKED.get() {
            return Ok(theorem.clone());
        }
        let products = omega_norm_terms();
        let left = open_stage(omega_norm_expand_left(&products)?)?;
        let middle = open_stage(omega_norm_match_expansions(&products)?)?;
        let right = open_stage(omega_norm_expand_right(&products)?)?;
        let cross = crate::kernel::trans(&crate::kernel::trans(&left, &middle)?, &right)?;
        let ((a, b), (c, d)) = products;
        let mut theorem = crate::kernel::z_intro(&a, &b, &c, &d, &cross)?;
        for name in VARS.iter().rev() {
            theorem = crate::kernel::all_intro(name, &theorem)?;
        }
        let _ = CHECKED.set(theorem.clone());
        Ok(theorem)
    }

    #[test]
    fn omega_stage_measurements() {
        let products = omega_norm_terms();
        for (t, steps) in [
            (omega_norm_expand_left(&products), 191_050),
            (omega_norm_match_expansions(&products), 375_050),
            (omega_norm_expand_right(&products), 188_331),
            (omega_norm_multiplicative(), 754_466),
        ] {
            let t = t.unwrap();
            assert_eq!(t.steps(), steps);
            assert!(t.hyps().is_empty());
            assert!(crate::peano::free_vars(t.concl()).is_empty());
            println!("omega steps={}", t.steps());
        }
    }

    #[test]
    fn omega_flat_leaf_refuses_wrong_coefficient() {
        let x = Expr::var("x");
        let error = partition_flat_sums(&[vec![Expr::lit(2), x.clone()]], &[vec![Expr::lit(3), x]])
            .unwrap_err();
        assert!(matches!(
            error,
            Error::Mismatch("ring: the partitions have different monomials")
        ));
        let error = partitioned_sum_at(
            &crate::finite_sum::Partition::checked().unwrap(),
            &[(0, Expr::var("x"))],
            &[(0, Expr::var("y"))],
            0..1,
        )
        .unwrap_err();
        assert!(matches!(
            error,
            Error::Mismatch("sum_equal: the two sides are not the same sum")
        ));
        println!("omega negative leaf: {error:?}");
    }

    /// `a + (... + b) = a + (... + (b + 0))`, with no reordering.
    pub fn add_terminal_zero(terms: &[Expr]) -> Result<Thm, Error> {
        use crate::kernel::{add_congr, refl, sym};
        match terms {
            [] => Err(Error::Shape("ring: a partition input cannot be empty")),
            [last] => sym(&peano::add_zero_at(last)?),
            [head, tail @ ..] => add_congr(&refl(head)?, &add_terminal_zero(tail)?),
        }
    }

    pub fn partitioned_sum_at(
        partition: &crate::finite_sum::Partition,
        left: &[(usize, Expr)],
        right: &[(usize, Expr)],
        ranks: std::ops::Range<usize>,
    ) -> Result<Thm, Error> {
        use crate::kernel::{add_congr, sym, trans};
        // Each branch is a stable filter on the two sequences. The host ranks say
        // where to split, never that two terms are equal: each leaf is checked by
        // ring_nf, and the kernel checks every middle term during transitivity.
        if ranks.len() <= 8 {
            let sum = |xs: &[(usize, Expr)]| {
                xs.iter()
                    .rev()
                    .fold(Expr::lit(0), |tail, (_, head)| head.clone() + tail)
            };
            return same_sum(&sum(left), &sum(right));
        }
        let mid = ranks.start + ranks.len() / 2;
        let split = |entries: &[(usize, Expr)]| -> Result<_, Error> {
            let tagged = entries
                .iter()
                .map(|(id, term)| (*id >= mid, term.clone()))
                .collect::<Vec<_>>();
            let proof = partition.split_sum(&tagged)?;
            let (a, b): (Vec<_>, Vec<_>) = entries.iter().cloned().partition(|(id, _)| *id < mid);
            Ok((proof, a, b))
        };
        let (ls, la, lb) = split(left)?;
        let (rs, ra, rb) = split(right)?;
        let a = partitioned_sum_at(partition, &la, &ra, ranks.start..mid)?;
        let b = partitioned_sum_at(partition, &lb, &rb, mid..ranks.end)?;
        trans(&trans(&ls, &add_congr(&a, &b)?)?, &sym(&rs)?)
    }
}

fn as_refusal(error: Error) -> Refusal {
    match error {
        Error::Shape(why) | Error::Mismatch(why) => Refusal::Broken(why),
        Error::Numeral(why) => Refusal::Broken(why),
    }
}

/// Whether a term is inside the fragment the normal forms decide: `+` and `*`
/// over variables, and nothing else.
fn in_fragment(term: &Expr) -> bool {
    match term {
        Expr::Var(_) => true,
        Expr::Add(a, b) | Expr::Mul(a, b) => in_fragment(a) && in_fragment(b),
        _ => false,
    }
}

/// The deepest a term may be nested before the normaliser refuses it.
///
/// `expand` recurses on the term's structure, so a term's depth is the stack the
/// builder would need, and a term deep enough aborts the process instead of
/// returning. The limit is measured, and the measurement says two things.
///
/// A right-nested sum of n summands is n levels deep: 10 summands is depth 10, 20
/// is 20, 100 is 100. So a cap in the low tens refuses ordinary sums - a cap of 10
/// refused a 20-summand sum that builds in 22,099 steps - and the cap has to sit
/// above anything the tree proves. 256 is above every sum this crate writes.
///
/// And depth does not predict the abort: the eight-variable norm identity, the
/// term the builder cannot finish, is **12** levels deep, shallower than a
/// 20-summand sum that builds fine. What stops the abort is `PROOF_BUDGET`, which
/// refuses that identity at 224 monomials and 2.7 million estimated steps. This
/// cap is the cheap guard against a pathologically nested term and nothing more,
/// and it says so rather than pretending to be the protection.
pub const MAX_DEPTH: usize = 256;

/// How deeply a term nests: the longest path from its root to a leaf.
pub fn depth(term: &Expr) -> usize {
    match term {
        Expr::Add(a, b) | Expr::Mul(a, b) => 1 + depth(a).max(depth(b)),
        Expr::Succ(a) => 1 + depth(a),
        Expr::App(_, args) | Expr::Sym(_, args) => {
            1 + args.iter().map(depth).max().unwrap_or(0)
        }
        _ => 1,
    }
}

/// The most kernel steps `ring_nf` will build before it refuses.
///
/// Calibrated on two measurements, because the failure it exists for is not a
/// slow proof, it is the OS killing the builder with no message at all: the
/// Karatsuba coefficient (20 monomials a side, 15,256 steps, builds in
/// milliseconds) is about 39,000 by this estimate and must pass; the norm's
/// multiplicativity (224 a side, 8,014 exchanges, killed at 3 s) is about 2.7
/// million and must not. Anything between them is a judgement, and the judgement
/// is that a proof of half a million kernel applications is not one this module
/// should start without being asked.
pub const PROOF_BUDGET: usize = 500_000;

/// What an identity is expected to cost, before any of it is built.
///
/// `monomials` is the larger side's expansion and `steps` is the kernel steps the
/// proof is estimated to take: the exchanges a reordering can need at worst,
/// priced at the ~100 steps each one measured, plus the expansion priced at the
/// ~250 steps per factor each product measured. It is an upper bound on purpose -
/// a builder that is killed by the OS is worse than one that refuses, because the
/// failure is indistinguishable from a crash and tells nobody what to change.
pub fn estimate(left: &Expr, right: &Expr) -> Size {
    let monomials = count_monomials(left).max(count_monomials(right));
    let exchanges = monomials.saturating_mul(monomials.saturating_sub(1)) / 2;
    let expansion = monomials.saturating_mul(4).saturating_mul(250);
    Size {
        monomials,
        exchanges,
        steps: exchanges.saturating_mul(100).saturating_add(expansion),
    }
}

/// The size of an identity, in the units the refusal names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Size {
    /// The larger side's monomial count.
    pub monomials: usize,
    /// The adjacent exchanges a reordering could need at worst.
    pub exchanges: usize,
    /// The kernel steps the whole proof is estimated to cost at worst.
    pub steps: usize,
}

/// How many monomials a term expands to, counted without building a proof.
///
/// A sum adds the two counts and a product multiplies them, which is the same
/// arithmetic `expand` does to its own lists; the count saturates rather than
/// wrapping, because the only use of the number is to compare it with a bound.
fn count_monomials(term: &Expr) -> usize {
    match term {
        Expr::Add(a, b) => count_monomials(a).saturating_add(count_monomials(b)),
        Expr::Mul(a, b) => count_monomials(a).saturating_mul(count_monomials(b)),
        _ => 1,
    }
}

/// Whether two key lists are the same multiset.
fn same_multiset(left: &[String], right: &[String]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut sorted_left = left.to_vec();
    let mut sorted_right = right.to_vec();
    sorted_left.sort();
    sorted_right.sort();
    sorted_left == sorted_right
}

/// A monomial's canonical key: its factors' keys in order, joined.
fn canonical_key(factors: &[Expr]) -> String {
    let mut keys: Vec<String> = factors.iter().map(key).collect();
    keys.sort();
    keys.join("*")
}

/// The canonical product of a monomial: its factors in key order.
fn canonical_product(factors: &[Expr]) -> Expr {
    let mut sorted = factors.to_vec();
    sorted.sort_by_key(key);
    nest_mul(&sorted).unwrap_or_else(|| Expr::lit(1))
}

/// The permutation that takes `source` to `target`: one index into `source` per
/// target position, taking an unused match first and an unused equal key after.
///
/// `None` when the two are not the same multiset. The order the matching is
/// tried in is what keeps the exchange count down: the first unused match is the
/// one that moves least.
fn permutation_of(target: &[String], source: &[String]) -> Option<Vec<usize>> {
    if target.len() != source.len() {
        return None;
    }
    let mut used = vec![false; source.len()];
    let mut out = Vec::with_capacity(target.len());
    for (at, wanted) in target.iter().enumerate() {
        let unused = |j: usize, have: &String| !used[j] && have == wanted;
        // The match in the position the target writes it in first: that is the
        // one that leaves the list alone, and the exchanges are what cost.
        let found = if at < source.len() && unused(at, &source[at]) {
            at
        } else {
            source.iter().enumerate().position(|(j, have)| unused(j, have))?
        };
        used[found] = true;
        out.push(found);
    }
    Some(out)
}

/// The number of adjacent exchanges a permutation takes.
fn inversions(perm: &[usize]) -> usize {
    let mut count = 0;
    for i in 0..perm.len() {
        for j in i + 1..perm.len() {
            if perm[i] > perm[j] {
                count += 1;
            }
        }
    }
    count
}

/// `nest(list) = nest(list)` with the two neighbours at `at` exchanged, and the
/// proof of it.
///
/// The two laws are the whole of the step: `add_comm`/`mul_comm` when nothing
/// follows the pair, and the associativity-and-commutativity chain
/// `swap`/`mul_swap` when something does. The step is lifted from the subterm it
/// is about to the whole list by the congruence rules alone.
fn exchange(terms: &[Expr], at: usize, product: bool) -> Result<Thm, Error> {
    let (x, y) = (
        terms.get(at).ok_or(Error::Shape("ring: an exchange past the end"))?,
        terms.get(at + 1).ok_or(Error::Shape("ring: an exchange past the end"))?,
    );
    let tail = &terms[at + 2..];
    let step = if product {
        match nest_mul(tail) {
            None => peano::mul_comm_at(x, y)?,
            Some(rest) => mul_swap(x, y, &rest)?,
        }
    } else {
        match nest(tail) {
            None => peano::add_comm_at(x, y)?,
            Some(rest) => swap(x, y, &rest)?,
        }
    };
    let whole = if product { nest_mul(terms) } else { nest(terms) }
        .ok_or(Error::Shape("ring: an empty list"))?;
    let mut path = Vec::with_capacity(at);
    for _ in 0..at {
        path.push(Dir::Right);
    }
    lift(&whole, &path, &step)
}

/// Move a list into the order `perm` names, one adjacent exchange at a time,
/// carrying the proof: `start` proves the term equals `nest(terms)`, and the
/// result proves it equals the list in its new order.
///
/// The exchanges are the ones a bubble pass finds - walk the list, exchange a
/// neighbour that is out of order, repeat until a pass finds nothing - because
/// that is the sequence with the fewest exchanges and the cheapest ones: an
/// exchange with nothing after it is one `comm`, and one in the middle of the
/// list is a `comm` and two `assoc`s. It performs exactly the inversions of the
/// permutation and never more.
fn permute(
    terms: &[Expr],
    perm: &[usize],
    start: Thm,
    product: bool,
) -> Result<(Vec<Expr>, Thm), Error> {
    // Where each element belongs, by its position in the list as it stands.
    let mut order = vec![0usize; perm.len()];
    for (target, &from) in perm.iter().enumerate() {
        if from >= order.len() {
            return Err(Error::Shape("ring: a permutation that is not one"));
        }
        order[from] = target;
    }
    let mut current = terms.to_vec();
    let mut theorem = start;
    let mut swapped = true;
    while swapped {
        swapped = false;
        for at in 0..current.len().saturating_sub(1) {
            if order[at] <= order[at + 1] {
                continue;
            }
            let step = exchange(&current, at, product)?;
            theorem = recorder::trans(&theorem, &step)?;
            current.swap(at, at + 1);
            order.swap(at, at + 1);
            swapped = true;
        }
    }
    Ok((current, theorem))
}

/// `nest(old) = nest(new)` from one equation per position.
fn map_sum(old: &[Expr], new: &[Expr], steps: &[Thm]) -> Result<Thm, Error> {
    match (old, new, steps) {
        ([], [], []) => Err(Error::Shape("ring: an empty sum")),
        ([_], [_], [step]) => Ok(step.clone()),
        ([_, rest @ ..], [_, more @ ..], [step, tail @ ..]) => {
            let moved = map_sum(rest, more, tail)?;
            recorder::add_congr(step, &moved)
        }
        _ => Err(Error::Shape("ring: a list and its equations disagree")),
    }
}

/// `left = right` when the two are the same polynomial, by sorting both sides into
/// the canonical order and joining them there.
///
/// This is the shape the prover used before this module existed, kept because it
/// is cheaper than moving one side when the lists are short: sorting a list that
/// is already sorted costs nothing, and the exchanges it does need are often the
/// ones at the end, which are one `comm` and not a `comm` and two `assoc`s.
fn sorted_both(
    left: &[Vec<Expr>],
    left_proof: Thm,
    right: &[Vec<Expr>],
    right_proof: Thm,
) -> Result<Thm, Error> {
    let sorted_left = sort_side(left, left_proof)?;
    let sorted_right = sort_side(right, right_proof)?;
    recorder::trans(&sorted_left, &recorder::sym(&sorted_right)?)
}

/// `term = nest(canonical order)`: the factors of every product in key order,
/// then the products themselves in key order.
fn sort_side(monomials: &[Vec<Expr>], proof: Thm) -> Result<Thm, Error> {
    let terms = mono_terms(monomials)?;
    let mut steps = Vec::with_capacity(monomials.len());
    let mut ordered = Vec::with_capacity(monomials.len());
    let mut factors_moved_any = false;
    for factors in monomials {
        let have: Vec<String> = factors.iter().map(key).collect();
        let mut wanted = have.clone();
        wanted.sort();
        let perm = permutation_of(&wanted, &have)
            .ok_or(Error::Shape("ring: a monomial is not the same product"))?;
        let product = nest_mul(factors).ok_or(Error::Shape("ring: an empty monomial"))?;
        let (list, step) = permute(factors, &perm, recorder::refl(&product)?, true)?;
        factors_moved_any |= list != *factors;
        steps.push(step);
        ordered.push(list);
    }
    // A product already in key order costs nothing, and a congruence step for it
    // would be a step in the proof that proves nothing: the chain is built only
    // when something moved.
    let moved_factors = if factors_moved_any {
        map_sum(&terms, &mono_terms(&ordered)?, &steps)?
    } else {
        recorder::refl(&nest(&terms).ok_or(Error::Shape("ring: an empty sum"))?)?
    };
    let have: Vec<String> = ordered.iter().map(|m| canonical_key(m)).collect();
    let mut wanted = have.clone();
    wanted.sort();
    let perm = permutation_of(&wanted, &have)
        .ok_or(Error::Shape("ring: the two sides are not the same polynomial"))?;
    let sorted_terms = mono_terms(&ordered)?;
    let start = recorder::refl(&nest(&sorted_terms).ok_or(Error::Shape("ring: an empty sum"))?)?;
    let (_, moved_list) = permute(&sorted_terms, &perm, start, false)?;
    recorder::trans(&proof, &recorder::trans(&moved_factors, &moved_list)?)
}

/// `source = nest(target)` when the two are the same polynomial.
///
/// The monomials move into `target`'s order first, then each product's factors
/// into the order `target` writes them in; a product that is already in that
/// order costs nothing, and `map_sum` joins the equations that were needed.
fn reorder_into(
    target: &[Vec<Expr>],
    source: &[Vec<Expr>],
    source_proof: Thm,
) -> Result<Thm, Error> {
    let source_terms = mono_terms(source)?;
    let target_terms = mono_terms(target)?;
    let source_term = nest(&source_terms).ok_or(Error::Shape("ring: an empty sum"))?;
    // The expansion that already is the other side's sum is the whole proof:
    // no exchange, no congruence step, nothing. This is the case the identities
    // in this crate are, and the check is one string comparison.
    if key(&source_term) == key(&nest(&target_terms).ok_or(Error::Shape("ring: an empty sum"))?) {
        return Ok(source_proof);
    }
    let target_keys: Vec<String> = target.iter().map(|m| canonical_key(m)).collect();
    let source_keys: Vec<String> = source.iter().map(|m| canonical_key(m)).collect();
    let perm = permutation_of(&target_keys, &source_keys)
        .ok_or(Error::Shape("ring: the two sides are not the same polynomial"))?;
    let start = recorder::refl(&source_term)?;
    let (moved_terms, moved_proof) = permute(&source_terms, &perm, start, false)?;
    let mut steps = Vec::with_capacity(perm.len());
    for (at, &from) in perm.iter().enumerate() {
        let factors = &source[from];
        let wanted: Vec<String> = target[at].iter().map(key).collect();
        let have: Vec<String> = factors.iter().map(key).collect();
        let factor_perm = permutation_of(&wanted, &have)
            .ok_or(Error::Shape("ring: a monomial is not the same product"))?;
        let product = nest_mul(factors).ok_or(Error::Shape("ring: an empty monomial"))?;
        let (_, step) = permute(factors, &factor_perm, recorder::refl(&product)?, true)?;
        steps.push(step);
    }
    let factors_moved = map_sum(&moved_terms, &target_terms, &steps)?;
    recorder::trans(&source_proof, &recorder::trans(&moved_proof, &factors_moved)?)
}

/// Write a term as a polynomial: its monomials, and the proof that the term is
/// their sum.
///
/// A sum adds the two monomial lists, a product multiplies them out with the
/// distributive law, and every other term is one monomial of one factor. The
/// order is the term's own: a monomial keeps the factors in the order the
/// product wrote them and the sum keeps its summands in place, so the proof of
/// an identity whose two sides expand alike is the two expansions and nothing
/// else.
fn expand(term: &Expr, limit: usize) -> Result<(Vec<Vec<Expr>>, Thm), Error> {
    match term {
        Expr::Add(a, b) => {
            let (left, left_proof) = expand(a, limit)?;
            let (right, right_proof) = expand(b, limit)?;
            let mut monomials = left.clone();
            monomials.extend(right.iter().cloned());
            if monomials.len() > limit {
                return Err(Error::Shape("expand: too many monomials"));
            }
            let merged = poly_sum(&monomials)?;
            let joined = recorder::add_congr(&left_proof, &right_proof)?;
            if *joined.concl() == Prop::Eq(term.clone(), merged) {
                return Ok((monomials, joined));
            }
            let app = append(&mono_terms(&left)?, &mono_terms(&right)?)?;
            Ok((monomials, recorder::trans(&joined, &app)?))
        }
        Expr::Mul(a, b) => {
            let (left, left_proof) = expand(a, limit)?;
            let (right, right_proof) = expand(b, limit)?;
            if left.len().saturating_mul(right.len()) > limit {
                return Err(Error::Shape("expand: too many monomials"));
            }
            let (monomials, product) = expand_mul(&left, &right)?;
            let merged = poly_sum(&monomials)?;
            let joined = recorder::mul_congr(&left_proof, &right_proof)?;
            if *joined.concl() == Prop::Eq(term.clone(), merged) {
                return Ok((monomials, joined));
            }
            Ok((monomials, recorder::trans(&joined, &product)?))
        }
        _ => {
            sigha_base::law!(catchall);
            Ok((vec![vec![term.clone()]], recorder::refl(term)?))
        }
    }
}

/// Every monomial of the left polynomial times every monomial of the right one.
fn expand_mul(left: &[Vec<Expr>], right: &[Vec<Expr>]) -> Result<(Vec<Vec<Expr>>, Thm), Error> {
    let (row, row_proof) = expand_row(&left[0], right)?;
    if left.len() == 1 {
        return Ok((row, row_proof));
    }
    let (rest, rest_proof) = expand_mul(&left[1..], right)?;
    let first_sum = nest_mul(&left[0]).ok_or(Error::Shape("expand_mul: an empty product"))?;
    let rest_sum = poly_sum(&left[1..])?;
    let right_sum = poly_sum(right)?;
    // `(first + rest) * right = first * right + rest * right`.
    let split = crate::peano::mul_distrib_right(&right_sum, &first_sum, &rest_sum)?;
    let joined = recorder::add_congr(&row_proof, &rest_proof)?;
    let mut monomials = row.clone();
    monomials.extend(rest.iter().cloned());
    let app = append(&mono_terms(&row)?, &mono_terms(&rest)?)?;
    Ok((monomials, recorder::trans(&recorder::trans(&split, &joined)?, &app)?))
}

/// One monomial times every monomial of a polynomial: `head * poly_sum(qs)`.
fn expand_row(factors: &[Expr], right: &[Vec<Expr>]) -> Result<(Vec<Vec<Expr>>, Thm), Error> {
    let head = nest_mul(factors).ok_or(Error::Shape("expand_row: an empty product"))?;
    let first = &right[0];
    let (monomial, first_proof) = mono_mul(factors, first)?;
    if right.len() == 1 {
        return Ok((vec![monomial], first_proof));
    }
    let (rest, rest_proof) = expand_row(factors, &right[1..])?;
    let first_sum = nest_mul(first).ok_or(Error::Shape("expand_row: an empty product"))?;
    let rest_sum = poly_sum(&right[1..])?;
    // `head * (first + rest) = head * first + head * rest`.
    let split = crate::peano::distrib_at(&head, &first_sum, &rest_sum)?;
    let joined = recorder::add_congr(&first_proof, &rest_proof)?;
    let mut monomials = Vec::with_capacity(1 + rest.len());
    monomials.push(monomial.clone());
    monomials.extend(rest.iter().cloned());
    let app = append(
        &[nest_mul(&monomial).ok_or(Error::Shape("expand_row: an empty monomial"))?],
        &mono_terms(&rest)?,
    )?;
    Ok((monomials, recorder::trans(&recorder::trans(&split, &joined)?, &app)?))
}

/// One monomial times one monomial: the factors joined, and the proof that the
/// product is that one.
fn mono_mul(left: &[Expr], right: &[Expr]) -> Result<(Vec<Expr>, Thm), Error> {
    let joined: Vec<Expr> = left.iter().chain(right.iter()).cloned().collect();
    Ok((joined, mul_append(left, right)?))
}

/// The terms of a polynomial, one monomial product per entry.
fn mono_terms(monomials: &[Vec<Expr>]) -> Result<Vec<Expr>, Error> {
    monomials
        .iter()
        .map(|mono| nest_mul(mono).ok_or(Error::Shape("poly: an empty monomial")))
        .collect()
}

/// The sum of a polynomial: its monomial products, added right to left.
fn poly_sum(monomials: &[Vec<Expr>]) -> Result<Expr, Error> {
    nest(&mono_terms(monomials)?).ok_or(Error::Shape("poly: an empty polynomial"))
}

/// The product of a monomial: `[a, b, c]` reads as `a * (b * c)`.
fn nest_mul(list: &[Expr]) -> Option<Expr> {
    let mut out: Option<Expr> = None;
    for term in list.iter().rev() {
        out = Some(match out {
            None => term.clone(),
            Some(acc) => term.clone() * acc,
        });
    }
    out
}

/// A right-nested sum of a list: `s1 + (s2 + (s3 + ...))`.
fn nest(list: &[Expr]) -> Option<Expr> {
    let mut out: Option<Expr> = None;
    for term in list.iter().rev() {
        out = Some(match out {
            None => term.clone(),
            Some(acc) => term.clone() + acc,
        });
    }
    out
}

/// `sum(a) + sum(b) = sum(a ++ b)`, by associativity, one element of `a` at a time.
fn append(left: &[Expr], right: &[Expr]) -> Result<Thm, Error> {
    let right_sum = nest(right).ok_or(Error::Shape("append: an empty sum"))?;
    let Some((last, prefix)) = left.split_last() else {
        return recorder::refl(&right_sum);
    };
    let mut lhs = last.clone();
    let mut rhs = last.clone() + right_sum.clone();
    let mut proof = recorder::refl(&rhs)?;
    for head in prefix.iter().rev() {
        let assoc = crate::peano::add_assoc_at(head, &lhs, &right_sum)?;
        let moved = recorder::add_congr(&recorder::refl(head)?, &proof)?;
        lhs = head.clone() + lhs;
        rhs = head.clone() + rhs;
        proof = recorder::trans(&recorder::trans(&assoc, &moved)?, &recorder::refl(&rhs)?)?;
    }
    Ok(proof)
}

/// `x + (y + rest) = y + (x + rest)`: two adjacent summands exchanged.
fn swap(x: &Expr, y: &Expr, rest: &Expr) -> Result<Thm, Error> {
    let assoc = recorder::sym(&crate::peano::add_assoc_at(x, y, rest)?)?; // x+(y+rest) = (x+y)+rest
    let commuted = recorder::add_congr(&crate::peano::add_comm_at(x, y)?, &recorder::refl(rest)?)?;
    let reassoc = crate::peano::add_assoc_at(y, x, rest)?;
    recorder::trans(&recorder::trans(&assoc, &commuted)?, &reassoc)
}

/// `nest_mul(left) * nest_mul(right) = nest_mul(left ++ right)`: `append` with
/// `mul_assoc` in place of `add_assoc`.
fn mul_append(left: &[Expr], right: &[Expr]) -> Result<Thm, Error> {
    match left {
        [] => {
            let whole = nest_mul(right).ok_or(Error::Shape("mul_append: an empty product"))?;
            recorder::refl(&whole)
        }
        [first, rest @ ..] => {
            let whole_list: Vec<Expr> = left.iter().chain(right.iter()).cloned().collect();
            let whole = nest_mul(&whole_list).ok_or(Error::Shape("mul_append: an empty product"))?;
            if rest.is_empty() {
                return recorder::refl(&whole);
            }
            let tail = nest_mul(rest).ok_or(Error::Shape("mul_append: an empty tail"))?;
            let right_product =
                nest_mul(right).ok_or(Error::Shape("mul_append: an empty product"))?;
            let inner = mul_append(rest, right)?;
            let moved = recorder::mul_congr(&recorder::refl(first)?, &inner)?;
            // `(first * tail) * right = first * (tail * right)`, forwards.
            let assoc = crate::peano::mul_assoc_at(first, &tail, &right_product)?;
            recorder::trans(&recorder::trans(&assoc, &moved)?, &recorder::refl(&whole)?)
        }
    }
}

/// `x * (y * rest) = y * (x * rest)`: two adjacent factors exchanged.
fn mul_swap(x: &Expr, y: &Expr, rest: &Expr) -> Result<Thm, Error> {
    let assoc = recorder::sym(&crate::peano::mul_assoc_at(x, y, rest)?)?;
    let commuted = recorder::mul_congr(&crate::peano::mul_comm_at(x, y)?, &recorder::refl(rest)?)?;
    let reassoc = crate::peano::mul_assoc_at(y, x, rest)?;
    recorder::trans(&recorder::trans(&assoc, &commuted)?, &reassoc)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn v(name: &str) -> Expr {
        Expr::var(name)
    }

    fn p(x: &Expr, y: &Expr) -> Expr {
        x.clone() * y.clone()
    }

    /// The two sides of `karatsuba_omega`'s coefficient identity, at eight
    /// variables: the same eight products written two ways.
    fn karatsuba() -> (Expr, Expr) {
        let (a1, a2, b1, b2) = (v("a1"), v("a2"), v("b1"), v("b2"));
        let (c1, c2, d1, d2) = (v("c1"), v("c2"), v("d1"), v("d2"));
        let (ac1, ac2) = (p(&a1, &c1) + p(&a2, &c2), p(&a1, &c2) + p(&a2, &c1));
        let (ad1, ad2) = (p(&a1, &d1) + p(&a2, &d2), p(&a1, &d2) + p(&a2, &d1));
        let (bc1, bc2) = (p(&b1, &c1) + p(&b2, &c2), p(&b1, &c2) + p(&b2, &c1));
        let (bd1, bd2) = (p(&b1, &d1) + p(&b2, &d2), p(&b1, &d2) + p(&b2, &d1));
        let (s1, s2) = (a1 + b1, a2 + b2);
        let (t1, t2) = (c1 + d1, c2 + d2);
        let (st1, st2) = (p(&s1, &t1) + p(&s2, &t2), p(&s1, &t2) + p(&s2, &t1));
        let direct_first = ad1.clone() + bc1.clone() + bd2.clone();
        let direct_second = ad2.clone() + bc2.clone() + bd1.clone();
        let karatsuba_first = st1 + ac2.clone() + bd2.clone() + bd2;
        let karatsuba_second = st2 + ac1.clone() + bd1.clone() + bd1;
        (
            direct_first + karatsuba_second,
            karatsuba_first + direct_second,
        )
    }

    #[test]
    fn the_karatsuba_identity_closes_in_one_trans() {
        let (left, right) = karatsuba();
        let theorem = ring_nf(&left, &right).expect("the two sides are the same polynomial");
        println!(
            "ring_nf karatsuba assumptions={} goal_size={} kernel_steps={}",
            theorem.hyps().len(),
            theorem.goal_size(),
            theorem.steps()
        );
        assert_eq!(theorem.hyps().len(), 0);
        assert_eq!(*theorem.concl(), Prop::Eq(left, right));
        // The two expansions already agree, so the proof is the two of them and
        // one `trans`. The hand chain `same_sum` ran before this was written was
        // 23,449 steps: it sorted both sides before comparing them, and the
        // sorts were 15,932 of that.
        assert_eq!(
            theorem.steps(),
            15_256,
            "the normaliser costs what this line says, and it is the number the report quotes"
        );
    }

    #[test]
    fn a_permuted_sum_is_the_same_sum() {
        let (a, b, c) = (v("a"), v("b"), v("c"));
        let left = (a.clone() + b.clone()) + c.clone();
        let right = c.clone() + (b.clone() + a.clone());
        let theorem = ring_nf(&left, &right).expect("a sum in another order");
        assert_eq!(theorem.hyps().len(), 0);
        assert_eq!(*theorem.concl(), Prop::Eq(left, right));
        println!("ring_nf permuted sum kernel_steps={}", theorem.steps());
    }

    #[test]
    fn a_product_of_sums_multiplies_out() {
        let (a, b, c, d) = (v("a"), v("b"), v("c"), v("d"));
        let left = (a.clone() + b.clone()) * (c.clone() + d.clone());
        let right = (a.clone() * c.clone() + a.clone() * d.clone())
            + (b.clone() * c.clone() + b.clone() * d.clone());
        let theorem = ring_nf(&left, &right).expect("the product multiplied out");
        assert_eq!(theorem.hyps().len(), 0);
        assert_eq!(*theorem.concl(), Prop::Eq(left, right));
        println!("ring_nf product of sums kernel_steps={}", theorem.steps());
    }

    #[test]
    fn a_different_polynomial_is_refuted_with_both_normal_forms() {
        let (a, b) = (v("a"), v("b"));
        let refusal = ring_nf(&(a.clone() + b.clone()), &a).expect_err("not the same polynomial");
        assert!(refusal.refutes(), "{refusal}");
        let (left, right) = refusal.normal_forms().expect("both normal forms");
        assert_eq!(peano::show_term(left), "(a + b)");
        assert_eq!(peano::show_term(right), "a");
        println!("ring_nf refusal: {refusal}");
    }

    #[test]
    fn a_numeral_is_outside_the_fragment_and_is_not_refuted() {
        let a = v("a");
        let two = Expr::Succ(Box::new(Expr::Succ(Box::new(Expr::lit(0)))));
        let refusal = ring_nf(&(two.clone() * a.clone()), &(a.clone() + a.clone()))
            .expect_err("a coefficient is not a monomial here");
        assert!(!refusal.refutes(), "{refusal}");
        assert_eq!(*refusal.normal_forms().unwrap().0, two * a.clone());
        println!("ring_nf outside the fragment: {refusal}");
    }

    #[test]
    fn the_eight_variable_norm_identity_is_refused_by_number() {
        // `N(x*y) = N(x)*N(y)` at the pairs, the identity the Euclidean lane
        // wants: `x = (a1 - a2) + (b1 - b2)w`, `y = (c1 - c2) + (d1 - d2)w`, and
        // `w^2 = -1 - w`. The refusal that stands in front of it names the size of
        // the proof it would take, and the depth of a side is measured here so the
        // two numbers are not confused: depth is not what refuses this one.
        let (a1, a2, b1, b2) = (v("a1"), v("a2"), v("b1"), v("b2"));
        let (c1, c2, d1, d2) = (v("c1"), v("c2"), v("d1"), v("d2"));
        let (nx, ny) = crate::z::norm_coordinates(&a1, &a2, &b1, &b2);
        let (mx, my) = crate::z::norm_coordinates(&c1, &c2, &d1, &d2);
        let px = p(&nx, &mx) + p(&ny, &my);
        let py = p(&nx, &my) + p(&ny, &mx);
        let real_first = p(&a1, &c1) + p(&a2, &c2) + p(&b1, &d2) + p(&b2, &d1);
        let real_second = p(&a1, &c2) + p(&a2, &c1) + p(&b1, &d1) + p(&b2, &d2);
        let imag_first = p(&a1, &d1) + p(&a2, &d2) + p(&b1, &c1) + p(&b2, &c2)
            + p(&b1, &d2) + p(&b2, &d1);
        let imag_second = p(&a1, &d2) + p(&a2, &d1) + p(&b1, &c2) + p(&b2, &c1)
            + p(&b1, &d1) + p(&b2, &d2);
        let (npx, npy) =
            crate::z::norm_coordinates(&real_first, &real_second, &imag_first, &imag_second);
        let left = npx + py;
        let right = px.clone() + npy;
        // Measured: this identity is 12 levels deep and the builder cannot finish
        // it, while a 20-summand sum is 20 levels deep and builds in 22,099 steps.
        // So depth does not refuse it, and the refusal that stands in front of it
        // is the size estimate.
        assert_eq!(depth(&left), 12);
        assert_eq!(depth(&right), 12);
        assert!(depth(&left) < MAX_DEPTH);
        match ring_nf(&left, &right) {
            Err(Refusal::TooBig { monomials, steps }) => {
                assert_eq!(monomials, 224);
                assert!(steps > PROOF_BUDGET);
            }
            other => panic!("expected a size refusal, got {other:?}"),
        }
        // What it would have cost if the depth had let it start: 224 monomials a
        // side and 8,014 exchanges at worst, about 2.7 million kernel steps.
        let estimate = estimate(&left, &right);
        assert_eq!(estimate.monomials, 224);
        assert!(estimate.steps > PROOF_BUDGET, "the estimate has to catch this one");
        // The smaller half of the same identity is inside both bounds and builds.
        assert!(normal_form_within(&px, MONOMIAL_LIMIT).is_ok());
    }


    #[test]
    fn term_list_partitions_prove_the_96_monomial_gaussian_norm() {
        // x = (a1 - a2) + i(b1 - b2) and y = (c1 - c2) + i(d1 - d2).
        // Multiplication and N(a+ib) = a*a+b*b are both computed as pairs.
        let [a, b, c, d] = [(v("a1"), v("a2")), (v("b1"), v("b2")),
            (v("c1"), v("c2")), (v("d1"), v("d2"))];
        let product = |x: &(Expr, Expr), y: &(Expr, Expr)| {
            (p(&x.0, &y.0) + p(&x.1, &y.1), p(&x.0, &y.1) + p(&x.1, &y.0))
        };
        let norm = |re: &(Expr, Expr), im: &(Expr, Expr)| {
            let (a, b) = product(re, re);
            let (c, d) = product(im, im);
            (a + c, b + d)
        };
        let ((ac, ca), (bd, db)) = (product(&a, &c), product(&b, &d));
        let ((ad, da), (bc, cb)) = (product(&a, &d), product(&b, &c));
        let (ab, cd) = (norm(&a, &b), norm(&c, &d));
        let (l1, l2) = norm(&(ac + db, ca + bd), &(ad + bc, da + cb));
        let (r1, r2) = product(&ab, &cd);
        let (left, right) = (l1.clone() + r2.clone(), r1.clone() + l2.clone());
        assert_eq!(estimate(&left, &right).monomials, 96);
        assert!(matches!(ring_nf(&left, &right), Err(Refusal::TooBig { monomials: 96, steps: 552_000 })));
        let equation = same_sum_by_partitions(&left, &right).unwrap();
        assert_eq!(equation.concl(), &Prop::Eq(left, right));
        let equality = crate::kernel::z_intro(&l1, &l2, &r1, &r2, &equation).unwrap();
        let mut theorem = equality;
        for name in ["d2", "d1", "c2", "c1", "b2", "b1", "a2", "a1"] {
            theorem = crate::kernel::all_intro(name, &theorem).unwrap();
        }
        assert!(theorem.hyps().is_empty());
        assert!(theorem.steps() < PROOF_BUDGET);
        println!("gaussian_norm_partitions monomials=96 estimate=552000 {}", theorem.measure_line());
    }

    #[test]
    fn partition_proof_refuses_different_polynomials() {
        let (a, b) = (v("a"), v("b"));
        assert!(same_sum_by_partitions(&(a.clone() + a), &b).is_err());
    }

    #[test]
    fn the_normal_form_of_a_term_is_its_canonical_sum() {
        let (a, b) = (v("a"), v("b"));
        let form = normal_form(&(b.clone() + a.clone())).expect("inside the fragment");
        assert_eq!(peano::show_term(&form), "(a + b)");
        assert!(!in_fragment(&Expr::lit(2)));
    }
}
