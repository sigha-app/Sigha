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
use crate::ops;
use crate::spot;

/// The work a search did, so a comparison is a number and not an adjective.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Forward points evaluated: one per tuple of the left-only variables.
    pub forward: u64,
    /// Backward points evaluated: one per tuple of the right-only variables.
    pub backward: u64,
    /// Backward values whose bit was set, and so were compared exactly. Zero in a domain with
    /// no filter.
    pub confirmations: u64,
    /// Backward values compared against the forward table, filter or no filter.
    pub compared: u64,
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
fn binders(prop: &Prop) -> (Vec<&str>, &Prop) {
    let mut names = Vec::new();
    let mut body = prop;
    loop {
        match body {
            Prop::All(name, inner) => {
                names.push(name.as_str());
                body = inner;
            }
            other => return (names, other),
        }
    }
}

/// Every variable a term mentions, in the order it is first read.
fn vars_of<'a>(term: &'a Term, out: &mut Vec<&'a str>) {
    match term {
        Term::Var(name) => {
            if !out.contains(&name.as_str()) {
                out.push(name.as_str());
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

/// The domain a search runs over: what a value is, and how the operations in the statement are
/// read. The search itself is the same code for both - the forward half, the backward half and
/// the meet - and only the values and the arithmetic change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Domain {
    /// The positive naturals up to `bound`: `add`, `mul` and `pow` are the arithmetic on them,
    /// and the meet is a Bloom filter over the forward values with an exact comparison behind it.
    Nat { bound: i128 },
    /// The field of `p` elements, `p` prime: the values are `0..p`, `add` is `(a + b) % p`,
    /// `mul` is `(a * b) % p` and `pow(a, k)` is the exponentiation by squaring, all of it in
    /// the field and not in the naturals. GF(2) is `Gf { p: 2 }` and not a second path.
    ///
    /// The meet is a direct comparison and there is no filter: the space of one of these is
    /// small enough that a filter over it filters nothing, and a filter that never filters is a
    /// claim about the domain that is not true of it.
    Gf { p: u64 },
}

impl Domain {
    /// Every value a binder may take, in the order the search enumerates them.
    pub fn values(&self) -> Vec<i128> {
        match self {
            Domain::Nat { bound } => (1..=*bound).collect(),
            Domain::Gf { p } => (0..*p).map(|v| v as i128).collect(),
        }
    }

    /// Whether this point is the one the search does not start at.
    ///
    /// The naturals do not contain zero at all: their values run from one, so the all-zero
    /// vector is not in the space and nothing has to be skipped. GF(2) does contain zero, and
    /// the two domains have to enumerate the same thing or the comparison between them is a
    /// comparison of two different searches. So GF(2) enumerates `Gf(2)^k` without the zero
    /// vector: a coordinate may be zero, the vector that is all zeros is not searched.
    pub fn is_the_zero_vector(&self, point: &[(String, i128)]) -> bool {
        match self {
            Domain::Nat { .. } => false,
            Domain::Gf { .. } => point.iter().all(|(_, value)| *value == 0),
        }
    }

    /// What a term is worth at a point, or `None` when this domain has no number for it.
    pub fn eval(&self, term: &Term, point: &[i128], vars: &[&str]) -> Option<i128> {
        match self {
            Domain::Nat { .. } => spot::eval(term, point, vars),
            Domain::Gf { p } => gf(term, point, vars, *p),
        }
    }
}

/// A term read in the field of `p` elements.
///
/// `add`, `mul` and `pow` are the field's own operations, and a product is taken in `u128` so
/// that the reduction is exact for every `p` a `u64` can hold: `p * p` overflows `i128` above
/// about `1.3e19`, which is a `u64`, so the wider intermediate is the honest one rather than a
/// bound nobody wrote down.
fn gf(term: &Term, point: &[i128], vars: &[&str], p: u64) -> Option<i128> {
    let p = p as u128;
    let reduce = |value: u128| Some((value % p) as i128);
    match term {
        Term::Lit(n) => reduce(*n % p),
        Term::Var(name) => {
            let at = vars.iter().position(|v| *v == name.as_str())?;
            let value = point.get(at).copied()?;
            if value < 0 { return None; }
            reduce((value as u128) % p)
        }
        Term::Name(name) if name == "zero" => Some(0),
        Term::Succ(inner) => {
            let inner = gf(inner, point, vars, p as u64)? as u128;
            reduce(inner + 1)
        }
        // In a field of prime order `a - b` is `a + (p - 1) * b`.
        Term::Sub(a, b) => {
            let a = gf(a, point, vars, p as u64)? as u128;
            let b = gf(b, point, vars, p as u64)? as u128;
            reduce(a + p - (b % p))
        }
        // A sign is not an element of the field; there is no negative to name.
        Term::Neg(_) => { sigha_base::law!(catchall); None }
        Term::Lam(..) => None,
        Term::App(head, args) => {
            let Term::Name(name) = head.as_ref() else {
                return None;
            };
            match (name.as_str(), args.as_slice()) {
                ("add", [a, b]) => {
                    let a = gf(a, point, vars, p as u64)? as u128;
                    let b = gf(b, point, vars, p as u64)? as u128;
                    reduce(a + b)
                }
                ("mul", [a, b]) => {
                    let a = gf(a, point, vars, p as u64)? as u128;
                    let b = gf(b, point, vars, p as u64)? as u128;
                    reduce(a * b)
                }
                ("pow", [a, b]) => {
                    let base = gf(a, point, vars, p as u64)? as u128;
                    let exponent = gf(b, point, vars, p as u64)?;
                    if exponent < 0 { return None; }
                    let mut out: u128 = 1;
                    let mut square = base % p;
                    let mut e = exponent as u128;
                    while e > 0 {
                        if e & 1 == 1 { out = (out * square) % p; }
                        square = (square * square) % p;
                        e >>= 1;
                    }
                    Some(out as i128)
                }
                _ => None,
            }
        }
        Term::Name(_) => { sigha_base::law!(catchall); None }
    }
}

/// Every tuple of `k` values taken from `values`, in order, until `f` says stop.
fn tuples(values: &[i128], k: usize, mut f: impl FnMut(&[i128]) -> bool) {
    if values.is_empty() {
        return;
    }
    let mut point = vec![values[0]; k];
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
            let next = values.iter().position(|v| *v == point[at]).map(|i| i + 1).unwrap_or(0);
            match values.get(next) {
                Some(v) => {
                    point[at] = *v;
                    break;
                }
                None => point[at] = values[0],
            }
        }
    }
}

/// Solve `prop` over `domain`, searching from both ends.
pub fn solve(prop: &Prop, domain: Domain) -> Result<Search, Refusal> {
    search(prop, domain, true)
}

/// The same search run to the end instead of stopping at the first solution: the cost of
/// exhausting the space, which is what a comparison between two searches is about. `solve` is
/// unchanged - a search that keeps going after it has an answer is a different search - and
/// this shares its enumeration so the counts are the same enumeration's.
pub fn count(prop: &Prop, domain: Domain) -> Result<Stats, Refusal> {
    search(prop, domain, false).map(|search| search.stats)
}

/// The single search run to the end, for the other side of the same comparison.
pub fn count_single(prop: &Prop, bound: i128) -> u64 {
    let (names, _) = binders(prop);
    let values = Domain::Nat { bound }.values();
    let mut visited = 0u64;
    let mut point = vec![0i128; names.len()];
    tuples(&values, names.len(), |tuple| {
        point.copy_from_slice(tuple);
        visited += 1;
        false
    });
    visited
}

fn search(prop: &Prop, domain: Domain, stop_at_the_first_answer: bool) -> Result<Search, Refusal> {
    let (names, body) = binders(prop);
    let Prop::Eq(left, right) = body else {
        return Err(Refusal::NotAnEquation);
    };
    let (mut left_vars, mut right_vars) = (Vec::new(), Vec::new());
    vars_of(left, &mut left_vars);
    vars_of(right, &mut right_vars);

    for name in &names {
        if left_vars.contains(name) && right_vars.contains(name) {
            return Err(Refusal::Shared(name.to_string()));
        }
    }
    // A variable the equation does not mention is a binder the search would enumerate for
    // nothing: every value of it is a solution, so the first one is the answer.
    let forward: Vec<&str> = names
        .iter()
        .filter(|name| left_vars.contains(name))
        .copied()
        .collect();
    let backward: Vec<&str> = names
        .iter()
        .filter(|name| right_vars.contains(name))
        .copied()
        .collect();

    // The two sides are lowered ONCE, before the search. The loops below run at every tuple
    // of their own variables, and the tree form asks the variable list for a name's position
    // and compares a function's name at every node of every tuple: that is the cost the flat
    // form exists to remove. `Domain::Gf` keeps its own reader - the field's arithmetic is
    // not the naturals' - so the lowering is only taken when the domain is `Nat`.
    let lowered: Option<(Vec<ops::Op>, Vec<ops::Op>)> = match domain {
        Domain::Nat { .. } => match (ops::lower(left, &names), ops::lower(right, &names)) {
            (Some(l), Some(r)) => Some((l, r)),
            // A side the flat form cannot read is one `spot::eval` may still refuse at a
            // point; falling back keeps the refusal where it was instead of moving it here.
            _ => None,
        },
        Domain::Gf { .. } => None,
    };
    let left_at = |point: &[i128]| -> Option<i128> {
        match &lowered {
            Some((l, _)) => ops::run(l, point),
            None => domain.eval(left, point, &names),
        }
    };
    let right_at = |point: &[i128]| -> Option<i128> {
        match &lowered {
            Some((_, r)) => ops::run(r, point),
            None => domain.eval(right, point, &names),
        }
    };

    let values = domain.values();
    let mut stats = Stats::default();
    // Eight bits per forward point, at least one word. The naturals get the filter; GF(2) has
    // four points in its whole space, so its meet is a direct comparison and this is `None`.
    let entries = values.len().saturating_pow(forward.len() as u32);
    let mut filter = match domain {
        Domain::Nat { .. } => Some(Filter::new(entries.saturating_mul(8))),
        Domain::Gf { .. } => None,
    };
    let mut table: Vec<(i128, Vec<i128>)> = Vec::new();

    // The forward half: the left side at every tuple of its own variables.
    let mut point = vec![0i128; names.len()];
    let mut forward_value: Option<i128> = None;
    tuples(&values, forward.len(), |tuple| {
        for (at, name) in forward.iter().enumerate() {
            let slot = names.iter().position(|n| n == name).expect("a binder");
            point[slot] = tuple[at];
        }
        match left_at(&point) {
            Some(value) => {
                if let Some(filter) = filter.as_mut() {
                    filter.set(value);
                }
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
    tuples(&values, backward.len(), |tuple| {
        for (at, name) in backward.iter().enumerate() {
            let slot = names.iter().position(|n| n == name).expect("a binder");
            point[slot] = tuple[at];
        }
        let Some(value) = right_at(&point) else {
            return true;
        };
        stats.backward += 1;
        if let Some(filter) = &filter {
            if !filter.maybe(value) {
                return false;
            }
            stats.confirmations += 1;
        }
        stats.compared += 1;
        // Every forward entry that carries this value, in the order the forward half produced
        // them: a match the domain does not start at is passed over and the next one is tried,
        // rather than ending the search on a point the space does not contain.
        for (_, forward_point) in table.iter().filter(|(v, _)| *v == value) {
            let mut solution = Vec::new();
            for name in &names {
                let value = if let Some(at) = forward.iter().position(|n| n == name) {
                    forward_point[at]
                } else {
                    let at = backward.iter().position(|n| n == name).expect("a binder");
                    tuple[at]
                };
                solution.push((name.to_string(), value));
            }
            if domain.is_the_zero_vector(&solution) {
                continue;
            }
            if !stop_at_the_first_answer {
                return false;
            }
            answer = Some(solution);
            return true;
        }
        false
    });

    stats.bits = filter.as_ref().map(|f| f.bits()).unwrap_or(0);
    Ok(Search { solution: answer, stats })
}

/// The equation with every binder replaced by the value the search found: the witness put into
/// the statement, which is what a proof of an instance is.
pub fn instantiate(prop: &Prop, point: &[(String, i128)]) -> Prop {
    fn term(t: &Term, point: &[(String, i128)]) -> Term {
        match t {
            Term::Var(name) => match point.iter().find(|(n, _)| n.as_str() == name.as_str()) {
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
            Term::Lam(name, body) => Term::Lam(*name, Box::new(term(body, point))),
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
            Prop::Exists(name, body) => Prop::Exists(*name, Box::new(walk(body, point))),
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
    let values = Domain::Nat { bound }.values();
    let mut answer = None;
    let mut visited = 0u64;
    let mut point = vec![0i128; names.len()];
    tuples(&values, names.len(), |tuple| {
        point.copy_from_slice(tuple);
        visited += 1;
        if spot::holds(prop, &point, &mut Vec::new()) == Some(true) {
            answer = Some(names.iter().map(|n| (*n).to_string()).zip(tuple.iter().copied()).collect());
            true
        } else {
            false
        }
    });
    (answer, visited)
}

#[cfg(test)]
mod tests {
    use super::{single, solve, Domain, Refusal};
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
        let found = solve(&prop, Domain::Nat { bound: 1000 }).expect("the sides are separable");
        let values = found
            .values()
            .expect("x=3, y=4, z=5 is a solution");
        assert!(values.iter().all(|v| *v >= 1), "the search leaves the positive values");
        let names = ["x", "y", "z"];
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
        let found = solve(&prop, Domain::Nat { bound: 1000 }).expect("the sides are separable");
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
        let two_way = solve(&prop, Domain::Nat { bound }).expect("separable");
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
        let found = solve(&prop, Domain::Nat { bound: 100 }).expect("separable");
        let point = found.solution.expect("3, 4, 5 solves it");
        let text = super::script(&prop, &point);
        println!("{text}");
        let env = crate::kernel::Env::nat();
        let theorem = crate::kernel::run_script(&env, &text)
            .unwrap_or_else(|why| panic!("the generated script does not close: {why}\n{text}"));
        assert_eq!(theorem.steps(), 1, "the proof is one step or the generator is doing more than substituting");
    }

    /// The same search, the same code, a different domain. In GF(2) `x^3` is `x`, so the
    /// equation is `x + y = z` and `[1, 1, 0]` solves it: the search must find it on the first
    /// collision, with no filter in the path. Over the naturals the same statement at 1000
    /// still finds nothing, which is what says the domain is a parameter and not a rewrite of
    /// the search.
    #[test]
    fn the_same_search_over_gf2_finds_a_point_the_naturals_do_not_have() {
        let prop = parse("forall x. forall y. forall z. x*x*x + y*y*y = z*z*z");

        let over_nat = solve(&prop, Domain::Nat { bound: 1000 }).expect("separable");
        assert!(over_nat.solution.is_none(), "the naturals returned {:?}", over_nat.values());

        let over_gf2 = solve(&prop, Domain::Gf { p: 2 }).expect("separable");
        let values = over_gf2.values().expect("GF(2) has solutions to x + y = z");
        // The solution comes out of the search and is not written here: GF(2) enumerates its
        // space without the zero vector, exactly as the naturals start at one, so the point that
        // falls out is the first non-zero one and it is the one that shows `x^3 = x`.
        assert_eq!(values, vec![1, 1, 0], "the search did not return the first non-zero solution");
        assert_eq!(over_gf2.stats.bits, 0, "GF(2) must not carry a Bloom filter");
        assert_eq!(over_gf2.stats.confirmations, 0, "GF(2) has no filter to confirm against");
        assert_eq!(over_gf2.stats.compared, 1, "one direct comparison is the whole meet");

        // The point is checked against the statement in the domain, not trusted: a search that
        // returns a tuple which does not solve the equation fails here.
        let (_, body) = super::binders(&prop);
        let crate::kernel::Prop::Eq(left, right) = body else { panic!("the statement is an equation") };
        let names = ["x", "y", "z"];
        let (l, r) = (
            Domain::Gf { p: 2 }.eval(left, &values, &names).expect("arithmetic in GF(2)"),
            Domain::Gf { p: 2 }.eval(right, &values, &names).expect("arithmetic in GF(2)"),
        );
        assert_eq!(l, r, "{values:?} is returned as a solution and does not solve the equation in GF(2)");
        println!("gf2: forward {} backward {} compared {} -> {values:?}", over_gf2.stats.forward, over_gf2.stats.backward, over_gf2.stats.compared);
    }

    /// `Gf { p: 7 }` against an enumeration that shares no code with the search.
    ///
    /// The enumeration is written here in the naturals with `%`: three loops, the same order the
    /// search visits its halves in, and the first non-zero point that solves the equation. If the
    /// two agree, the search's field arithmetic and its order are both what the statement says;
    /// a search that agreed with itself would prove nothing, which is why this is a second
    /// implementation and not a second call.
    #[test]
    fn the_field_of_seven_agrees_with_an_enumeration_written_here() {
        let p: i128 = 7;
        let prop = parse("forall x. forall y. forall z. x*x*x + y*y*y = z*z*z");
        let found = solve(&prop, Domain::Gf { p: p as u64 })
            .expect("separable")
            .values()
            .expect("x^3 + y^3 = z^3 has a non-zero solution in the field of seven");

        let mut expected: Option<Vec<i128>> = None;
        'search: for z in 0..p {
            for x in 0..p {
                for y in 0..p {
                    if (x * x * x + y * y * y) % p == (z * z * z) % p && !(x == 0 && y == 0 && z == 0) {
                        expected = Some(vec![x, y, z]);
                        break 'search;
                    }
                }
            }
        }
        println!("gf(7): the search found {found:?}, the enumeration found {expected:?}");
        assert_eq!(Some(found), expected, "the search and the enumeration disagree in the field of seven");
    }

    /// A variable on both sides is refused with a reason, not searched badly: the table would
    /// have to be rebuilt per value of it, which is the single search again.
    #[test]
    fn a_shared_variable_is_refused() {
        let prop = parse("forall x. forall y. x*y = y*y");
        assert_eq!(solve(&prop, Domain::Nat { bound: 4 }).err(), Some(Refusal::Shared("y".to_string())));
    }

    /// A statement that is not an equation is refused rather than read as one.
    #[test]
    fn a_conjunction_is_not_an_equation() {
        let prop = parse("forall x. (x = x) /\\ (x = x)");
        assert_eq!(solve(&prop, Domain::Nat { bound: 4 }).err(), Some(Refusal::NotAnEquation));
    }
}
