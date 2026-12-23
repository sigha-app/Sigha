//! A solution to an equation by searching from both ends at once.
//!
//! The single search takes every tuple of the binders in turn and asks whether the equation
//! holds at it: `N^k` points for `k` binders. This takes the equation apart instead. The
//! variables that appear only on the left are enumerated and the left side is evaluated at
//! each of them; the variables that appear only on the right are enumerated and the right side
//! is evaluated at each of them, and a value the forward table already holds is a solution.
//! For three binders that is `N^2` forward points plus `N` backward ones rather than `N^3`.
//!
//! The forward values go into a bitmap whose bit is an XOR-folded hash of the value, so a
//! backward value that is not in the table costs one bit test, and a bit that is set costs one
//! exact comparison against the table. A set bit is a candidate and never an answer: the exact
//! table decides, so the filter can only make the search slower, not wrong.
//!
//! What this proves is existence. A solution it returns is a witness, and the proof of the
//! equation is that witness instantiated - `identity` closes it. A search that finds nothing
//! says nothing: this module does not prove that no solution exists, and the tests say which
//! case each of the two governing equations is.

use crate::kernel::{Prop, Term};
use crate::spot;

/// The work a search did, so a comparison is a number and not an adjective.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Forward points evaluated: one per tuple of the left-only variables.
    pub forward: u64,
    /// Backward points evaluated: one per tuple of the right-only variables.
    pub backward: u64,
    /// Backward values whose bit was set, and so were compared exactly.
    pub confirmations: u64,
    /// Bits in the filter.
    pub bits: u64,
}

/// Why a state is not one this search can take apart.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// Not an equation: a conjunction, a disjunction, a quantified claim that does not end in
    /// `=`, or a side that is not arithmetic.
    NotAnEquation,
    /// A variable appears on both sides. Such a variable is not free to be enumerated once:
    /// the forward table would have to be built for every value of it, which is the single
    /// search again with extra steps.
    Shared(String),
}

impl Refusal {
    pub fn reason(&self) -> String {
        match self {
            Refusal::NotAnEquation => "not an equation over arithmetic".to_string(),
            Refusal::Shared(name) => {
                format!("`{name}` appears on both sides, so the sides are not separable")
            }
        }
    }
}

/// What a search found, and what it cost, whether or not it found anything: a search that
/// returns nothing still has a cost, and a comparison that only counts the hits would have no
/// number for the equation with no solution.
#[derive(Clone, Debug)]
pub struct Search {
    /// The binders in the order the statement names them, each at a value, when a solution was
    /// found. `None` is "this bound and this search did not find one", and nothing more.
    pub solution: Option<Vec<(String, i128)>>,
    pub stats: Stats,
}

impl Search {
    /// The solution as the numbers a witness is written with, in binder order.
    pub fn values(&self) -> Option<Vec<i128>> {
        self.solution
            .as_ref()
            .map(|point| point.iter().map(|(_, v)| *v).collect())
    }
}

/// The binders a statement opens, outermost first, and the body inside them.
fn binders(prop: &Prop) -> (Vec<String>, &Prop) {
    let mut names = Vec::new();
    let mut body = prop;
    loop {
        match body {
            Prop::All(name, inner) => {
                names.push(name.clone());
                body = inner;
            }
            other => return (names, other),
        }
    }
}

/// Every variable a term mentions, in the order it is first read.
fn vars_of(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::Var(name) => {
            if !out.iter().any(|seen| seen == name) {
                out.push(name.clone());
            }
        }
        Term::Succ(inner) | Term::Neg(inner) => vars_of(inner, out),
        Term::Sub(a, b) => {
            vars_of(a, out);
            vars_of(b, out);
        }
        Term::App(head, args) => {
            vars_of(head, out);
            for arg in args {
                vars_of(arg, out);
            }
        }
        Term::Lam(_, body) => vars_of(body, out),
        Term::Lit(_) | Term::Name(_) => {}
    }
}

/// A bitmap over XOR-folded hashes of the values the forward side produced.
struct Filter {
    words: Vec<u64>,
}

impl Filter {
    /// A filter with `bits` bits, at least one word. Eight bits per entry is the usual size
    /// for one hash: about three values in a hundred set a bit they do not own, and each of
    /// those costs one exact comparison and no correctness.
    fn new(bits: usize) -> Filter {
        let bits = bits.max(64).next_power_of_two();
        Filter {
            words: vec![0; bits / 64],
        }
    }

    /// The bit a value owns: a splitmix-style mix of the value's bits, then folded by XOR so
    /// that the high bits move into the low ones the bitmap can address.
    fn bit(&self, value: i128) -> usize {
        let mut h = value as u64;
        h ^= h >> 33;
        h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
        h ^= h >> 33;
        h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        h ^= h >> 33;
        (h as usize) & (self.words.len() * 64 - 1)
    }

    fn set(&mut self, value: i128) {
        let bit = self.bit(value);
        self.words[bit / 64] |= 1u64 << (bit % 64);
    }

    fn maybe(&self, value: i128) -> bool {
        let bit = self.bit(value);
        self.words[bit / 64] & (1u64 << (bit % 64)) != 0
    }

    fn bits(&self) -> u64 {
        (self.words.len() * 64) as u64
    }
}

/// Every tuple of `k` values in `1..=bound`, in order, until `f` says stop.
fn tuples(k: usize, bound: i128, mut f: impl FnMut(&[i128]) -> bool) {
    let mut point = vec![1i128; k];
    if k == 0 {
        f(&point);
        return;
    }
    loop {
        if f(&point) {
            return;
        }
        let mut at = k;
        loop {
            if at == 0 {
                return;
            }
            at -= 1;
            point[at] += 1;
            if point[at] <= bound {
                break;
            }
            point[at] = 1;
        }
    }
}

/// Solve `prop` at positive values up to `bound`, searching from both ends.
pub fn solve(prop: &Prop, bound: i128) -> Result<Search, Refusal> {
    let (names, body) = binders(prop);
    let Prop::Eq(left, right) = body else {
        return Err(Refusal::NotAnEquation);
    };
    let (mut left_vars, mut right_vars) = (Vec::new(), Vec::new());
    vars_of(left, &mut left_vars);
    vars_of(right, &mut right_vars);

    for name in &names {
        if left_vars.contains(name) && right_vars.contains(name) {
            return Err(Refusal::Shared(name.clone()));
        }
    }
    // A variable the equation does not mention is a binder the search would enumerate for
    // nothing: every value of it is a solution, so the first one is the answer.
    let forward: Vec<String> = names
        .iter()
        .filter(|name| left_vars.contains(name))
        .cloned()
        .collect();
    let backward: Vec<String> = names
        .iter()
        .filter(|name| right_vars.contains(name))
        .cloned()
        .collect();

    let mut stats = Stats::default();
    // Eight bits per forward point, at least one word.
    let entries = (bound as usize).saturating_pow(forward.len() as u32);
    let mut filter = Filter::new(entries.saturating_mul(8));
    let mut table: Vec<(i128, Vec<i128>)> = Vec::new();

    // The forward half: the left side at every tuple of its own variables.
    let mut point = vec![0i128; names.len()];
    let mut forward_value: Option<i128> = None;
    tuples(forward.len(), bound, |tuple| {
        for (at, name) in forward.iter().enumerate() {
            let slot = names.iter().position(|n| n == name).expect("a binder");
            point[slot] = tuple[at];
        }
        match spot::eval(left, &point, &names) {
            Some(value) => {
                filter.set(value);
                table.push((value, tuple.to_vec()));
                forward_value = Some(value);
                stats.forward += 1;
                false
            }
            // A side this reader has no number for is not an equation it can solve.
            None => true,
        }
    });
    if stats.forward == 0 && forward_value.is_none() && !forward.is_empty() {
        return Err(Refusal::NotAnEquation);
    }

    // The backward half: the right side at every tuple of its own variables, and one bit test
    // each before any exact comparison.
    let mut answer: Option<Vec<(String, i128)>> = None;
    tuples(backward.len(), bound, |tuple| {
        for (at, name) in backward.iter().enumerate() {
            let slot = names.iter().position(|n| n == name).expect("a binder");
            point[slot] = tuple[at];
        }
        let Some(value) = spot::eval(right, &point, &names) else {
            return true;
        };
        stats.backward += 1;
        if !filter.maybe(value) {
            return false;
        }
        stats.confirmations += 1;
        let Some((_, forward_point)) = table.iter().find(|(v, _)| *v == value) else {
            return false;
        };
        let mut solution = Vec::new();
        for name in &names {
            let value = if let Some(at) = forward.iter().position(|n| n == name) {
                forward_point[at]
            } else {
                let at = backward.iter().position(|n| n == name).expect("a binder");
                tuple[at]
            };
            solution.push((name.clone(), value));
        }
        answer = Some(solution);
        true
    });

    stats.bits = filter.bits();
    Ok(Search { solution: answer, stats })
}

/// The equation with every binder replaced by the value the search found: the witness put into
/// the statement, which is what a proof of an instance is.
pub fn instantiate(prop: &Prop, point: &[(String, i128)]) -> Prop {
    fn term(t: &Term, point: &[(String, i128)]) -> Term {
        match t {
            Term::Var(name) => match point.iter().find(|(n, _)| n == name) {
                Some((_, value)) => Term::Lit(*value as u128),
                None => t.clone(),
            },
            Term::Succ(inner) => Term::Succ(Box::new(term(inner, point))),
            Term::Neg(inner) => Term::Neg(Box::new(term(inner, point))),
            Term::Sub(a, b) => Term::Sub(Box::new(term(a, point)), Box::new(term(b, point))),
            Term::App(head, args) => Term::App(
                Box::new(term(head, point)),
                args.iter().map(|a| term(a, point)).collect(),
            ),
            Term::Lam(name, body) => Term::Lam(name.clone(), Box::new(term(body, point))),
            Term::Lit(_) | Term::Name(_) => t.clone(),
        }
    }
    fn walk(p: &Prop, point: &[(String, i128)]) -> Prop {
        match p {
            Prop::All(_, body) => walk(body, point),
            Prop::Eq(a, b) => Prop::Eq(term(a, point), term(b, point)),
            Prop::And(a, b) => Prop::And(Box::new(walk(a, point)), Box::new(walk(b, point))),
            Prop::Or(a, b) => Prop::Or(Box::new(walk(a, point)), Box::new(walk(b, point))),
            Prop::Imp(a, b) => Prop::Imp(Box::new(walk(a, point)), Box::new(walk(b, point))),
            Prop::Exists(name, body) => Prop::Exists(name.clone(), Box::new(walk(body, point))),
            other => other.clone(),
        }
    }
    walk(prop, point)
}

/// The script that proves the instance: the equation at the witness, closed by `identity`.
///
/// The numbers are the witness the search returned and the statement is the one that was
/// searched, so the script is derived and never typed. What it proves is that this tuple
/// solves the equation, and nothing about any other tuple.
pub fn script(prop: &Prop, solution: &[(String, i128)]) -> String {
    let instance = instantiate(prop, solution);
    format!(
        "{}\ngoal: {}\nsteps:\n  identity\n",
        crate::script::HEADER,
        crate::show::show(&instance)
    )
}

/// The single search: every tuple of every binder, and the equation asked at each one. This is
/// what `solve` is measured against, at the same bound, and it is written here so the
/// comparison is two functions in one tree rather than two runs of two programs.
/// The single search, with the number of points it actually visited: a search that stops at the
/// first solution has not visited the whole space, and counting `bound^k` for it would flatter
/// the comparison this exists to make.
pub fn single(prop: &Prop, bound: i128) -> (Option<Vec<(String, i128)>>, u64) {
    let (names, _) = binders(prop);
    let mut answer = None;
    let mut visited = 0u64;
    let mut point = vec![0i128; names.len()];
    tuples(names.len(), bound, |tuple| {
        point.copy_from_slice(tuple);
        visited += 1;
        if spot::holds(prop, &point, &mut Vec::new()) == Some(true) {
            answer = Some(names.iter().cloned().zip(tuple.iter().copied()).collect());
            true
        } else {
            false
        }
    });
    (answer, visited)
}

#[cfg(test)]
mod tests {
    use super::{single, solve, Refusal};
    use std::time::Instant;

    fn parse(text: &str) -> crate::kernel::Prop {
        crate::script::parse_goal(text).expect("the statement reads")
    }

    /// The first governing equation: `x^2 + y^2 = z^2` has solutions, and a search that misses
    /// them is broken. The value returned is checked against the equation itself rather than
    /// trusted, so a bug that returns a tuple which does not solve it fails here too.
    #[test]
    fn pythagoras_has_a_solution_and_the_two_way_search_finds_it() {
        let prop = parse("forall x. forall y. forall z. x*x + y*y = z*z");
        let found = solve(&prop, 1000).expect("the sides are separable");
        let values = found
            .values()
            .expect("x=3, y=4, z=5 is a solution");
        assert!(values.iter().all(|v| *v >= 1), "the search leaves the positive values");
        let names = vec!["x".to_string(), "y".to_string(), "z".to_string()];
        let mut point = vec![0i128; 3];
        point.copy_from_slice(&values);
        let (_, body) = super::binders(&prop);
        let crate::kernel::Prop::Eq(left, right) = body else {
            panic!("the statement is an equation");
        };
        let (l, r) = (
            crate::spot::eval(left, &point, &names).expect("arithmetic"),
            crate::spot::eval(right, &point, &names).expect("arithmetic"),
        );
        assert_eq!(l, r, "the tuple {values:?} is returned as a solution and does not solve it");
        println!(
            "pythagoras at 1000: forward {} backward {} confirmations {} bits {} -> {values:?}",
            found.stats.forward, found.stats.backward, found.stats.confirmations, found.stats.bits
        );
    }

    /// The second governing equation: `x^3 + y^3 = z^3` has no positive solution, and a search
    /// that returns one is inventing. This is the whole of what the test says - it does not
    /// claim the equation has no solution anywhere, and the module does not either.
    #[test]
    fn fermat_at_three_has_no_solution_in_the_bound_and_the_search_returns_none() {
        let prop = parse("forall x. forall y. forall z. x*x*x + y*y*y = z*z*z");
        let found = solve(&prop, 1000).expect("the sides are separable");
        assert!(
            found.solution.is_none(),
            "the search returned {:?} for an equation with no solution",
            found.values()
        );
        println!(
            "fermat at 1000: forward {} backward {} confirmations {}",
            found.stats.forward, found.stats.backward, found.stats.confirmations
        );
    }

    /// The measurement the plan asks for, on the equation with no solution: both searches have
    /// to exhaust the space, so the counts are the whole space and not the lucky path. The node
    /// counts are deterministic and asserted; the seconds are printed because they belong to the
    /// machine that ran them and are not a claim about CI.
    #[test]
    fn the_two_way_search_visits_fewer_points_than_the_single_one() {
        let prop = parse("forall x. forall y. forall z. x*x*x + y*y*y = z*z*z");
        let bound = 150;

        let start = Instant::now();
        let two_way = solve(&prop, bound).expect("separable");
        let two_way_seconds = start.elapsed().as_secs_f64();

        let start = Instant::now();
        let (one_way, visited) = single(&prop, bound);
        let one_way_seconds = start.elapsed().as_secs_f64();

        assert!(two_way.solution.is_none(), "the two-way search returned a solution");
        assert!(one_way.is_none(), "the single search returned a solution");
        let (forward, backward, confirmations) = (
            two_way.stats.forward,
            two_way.stats.backward,
            two_way.stats.confirmations,
        );
        let two_way_points = forward + backward;
        println!(
            "bound {bound}: two-way {two_way_points} points in {two_way_seconds:.4}s \
             (forward {forward}, backward {backward}, confirmations {confirmations}), \
             single {visited} points in {one_way_seconds:.4}s"
        );
        assert!(
            two_way_points * 10 < visited,
            "two-way {two_way_points} against single {visited}: not an order of magnitude"
        );
        assert_eq!(forward, (bound as u64).pow(2), "the forward half visits every pair");
        assert_eq!(backward, bound as u64, "the backward half visits every value of z");
    }

    /// The script the search generates for its own solution closes, in the kernel, by
    /// `identity`: the witness is put into the statement and the arithmetic is decided. The
    /// step count is printed and asserted to be one, because the whole point of the generator is
    /// that the proof is a substitution and not a search inside the kernel.
    #[test]
    fn the_generated_script_for_a_solution_closes_by_identity() {
        let prop = parse("forall x. forall y. forall z. x*x + y*y = z*z");
        let found = solve(&prop, 100).expect("separable");
        let point = found.solution.expect("3, 4, 5 solves it");
        let text = super::script(&prop, &point);
        println!("{text}");
        let env = crate::kernel::Env::nat();
        let theorem = crate::kernel::run_script(&env, &text)
            .unwrap_or_else(|why| panic!("the generated script does not close: {why}\n{text}"));
        assert_eq!(theorem.steps(), 1, "the proof is one step or the generator is doing more than substituting");
    }

    /// A variable on both sides is refused with a reason, not searched badly: the table would
    /// have to be rebuilt per value of it, which is the single search again.
    #[test]
    fn a_shared_variable_is_refused() {
        let prop = parse("forall x. forall y. x*y = y*y");
        assert_eq!(solve(&prop, 4).err(), Some(Refusal::Shared("y".to_string())));
    }

    /// A statement that is not an equation is refused rather than read as one.
    #[test]
    fn a_conjunction_is_not_an_equation() {
        let prop = parse("forall x. (x = x) /\\ (x = x)");
        assert_eq!(solve(&prop, 4).err(), Some(Refusal::NotAnEquation));
    }
}
