//! `cargo xtask trust`: the trust counter, one matrix over the input surface.
//!
//! The owner's goal for this tree is that it grows while the variables shrink and
//! the trust grows. That sentence needs a number with a direction, and the number
//! is a matrix: one row per crate, five states, and the count of functions in
//! each. A row of the matrix is where a crate stands; the change in each cell is
//! where it is going. A matrix that does not move is not trust.
//!
//! The population is the input surface `cargo xtask claims` walks: every function
//! in the crates that take bytes from outside, plus the root crate's format files.
//! The unit is a function, and the five states are exclusive, so the five cells of
//! a row add up to the row's function count. That is enforced twice: by
//! construction, because every function in the surface is read once and decided by
//! exactly one branch of `state_of`, and by a check on the pin's own rows, because
//! a hand-edited row is the one place a hole can come from. There is no `other`
//! column: a function the claims scan cannot classify stops the run. A site is
//! decided by the first of these that holds:
//!
//! - `proven`: a named number with a proof. A row in `gates/contracts.tsv` whose
//!   status is `proved`, or a `claim!` classed `proven: <theorem>` where a theorem
//!   of that name is in the tree. The gate can see that the name exists and not
//!   that the proof is about this claim; the matrix says `proven` and the review
//!   is what checks the rest.
//! - `measured`: a named number with a measurement, in one of two kinds that the table
//!   prints apart and never adds together. **By a number** is a record that states the
//!   bound itself: a `contracts.tsv` row whose status is `described` and whose bound
//!   column holds a number, or a `claim!` classed `described: <file>#<row>` where the row
//!   is in the tree and says it is not a proof. **By a class rule** is a record that
//!   states a shape and no bound: a `described` row with its bound column empty. The
//!   first is a fact about behaviour and the second is a fact about the shape of a body,
//!   and a rule that reads shape can be right about a function whose behaviour nobody
//!   measured. Adding the two would let the second hide inside the first, which is the
//!   flattery this table exists to refuse.
//! - `named`: somebody wrote something about it and it is not a number. A claim
//!   classed `unknown:` with a reason a reader can check, a `no-claim:` reason of
//!   the same kind, or a `contracts.tsv` row that is neither proved nor described
//!   - a row that says no test reaches the site is a person having looked at it.
//! - `unnamed`: no claim, no `no-claim:` reason, no contract row. This is the set
//!   `CLAIM_PIN` counts, less the edge rows below, and it is the column that has to
//!   reach zero.
//! - `edge`: a site whose value cannot be a function of its arguments at all,
//!   because it reads a file, the network, a clock, the operating system, the
//!   graphics device, or the number of threads. A row in `gates/trust/edges.tsv`
//!   says which and why, and the reason is the record a reviewer checks. An edge is
//!   neither debt nor trust: it is a variable no amount of work removes, and it is
//!   counted apart so it can neither flatter the other four nor be used to hide
//!   debt. A row that names a site which is already `proven` or `measured` is
//!   refused, because an edge row pays no debt and there is none there to pay.
//!
//! Two numbers go over the table, and they are different questions:
//!
//! - **unknown** = `named` + `unnamed`. The absolute count of functions that carry
//!   no number, and the number that has to come down. It is the one a ratio cannot
//!   flatter: a hundred trivial proofs do not move it.
//!
//!   An edge row moves a site out of that number without doing any work on it, and
//!   that is the one way it can fall dishonestly. So the edge column is printed
//!   beside it, the two deltas are read together, and the line says when the fall is
//!   the edge rows: a site that moved from `unnamed` to `edge` is a classification,
//!   not a repair, and the table is what keeps the two apart.
//! - **proofs that replaced measurements** = `proven` / (`proven` + `measured`),
//!   computed twice and printed as two lines, once over each kind. Of the sites that
//!   carry a record, how many carry a proof rather than a record of that kind. Each has
//!   to go up, and each is printed with its denominator, because a ratio over a set of
//!   twelve is not a property of the tree.
//!
//!   The name of the line is what fixes the condition: a proof can only have *replaced*
//!   a measurement if a measurement was there to replace. On a tree where a kind is 0 its
//!   ratio is printed `n/a` with the reason, and never 100%: measured on 13 December, the
//!   line read `12 of 12 (100%); 0 measured`, which is a perfect score for a substitution
//!   that never happened. The two kinds are never summed into one ratio for the same
//!   reason: a shape rule counted with a number is a shape rule wearing a number's
//!   clothes.
//!
//! - **units**: the work of naming the `unnamed` column, not a count of knowledge. A unit
//!   is a `(file, type)` pair - the type whose `impl` block holds the function, with every
//!   block for one type in one file counted once - plus one unit for each file that holds
//!   a free function. It is printed beside `functions` because the two are not
//!   alternatives: 4567 functions in 692 units is 692 sentences to write and 4567
//!   functions to name, and a table showing one of those numbers alone would be answering
//!   a question nobody asked. It may not rise, because it is work.
//!
//! A row in `gates/trust/edges.tsv` names a function by `path::function`, and a file
//! that defines one name more than once is where a key stops being an answer: `tcp.rs`
//! has a `new` that takes a clock reading and a `new` that wraps a reader. A row there
//! must carry a discriminator - `path::function -> <the return type>`, the type the
//! signature writes - and a key that still cannot name one function is refused, not
//! counted on the first of them or on all of them. The counter would rather leave a
//! site in the debt columns than decide which function a row meant.
//!
//! The pin this file held before the `measured` column was split is not readable: the file
//! has eight columns now and the reader refuses a row with any other number rather than
//! guessing which column a number was in. The break is deliberate and taken once, and the
//! top of `matrix.tsv` says so, so a reader a year from now does not read it as corruption.
//!
//! The pin is the matrix, not a number: `gates/trust/matrix.tsv` holds every cell,
//! and `--check` refuses the movements that are regressions. A single pinned total
//! would let one crate's growth hide behind another crate's repair, which is the
//! swap the `CLAIM_PIN` comment already records as the price of a single count.
//! `--write` re-pins the matrix and prints the change it recorded, so the next
//! commit carries the new numbers and the movement is in the history rather than in
//! a person's memory.
//!
//! The allowed movements, which `--check` enforces per crate:
//!
//! - `measured` to `proven` is the one the counter exists for: a measurement
//!   replaced by a proof. It is allowed, and the cell rules below are written so it
//!   is the only way `measured` may fall.
//! - `proven` to `measured` is refused. A proof that became a measurement lost
//!   something, and the repair is the proof rather than the pin.
//! - `unnamed` to anything is allowed: a function that was silent and now carries a
//!   claim, a reason, a contract row or an edge row has moved in the right
//!   direction, whichever column it landed in.
//! - `named` and `unnamed` may not rise, `proven` may not fall, and the set of sites
//!   that carry a number (`proven` + `measured`) may not shrink. Those four rules
//!   are the whole transition table: `proven` up or level, `measured` up or moved
//!   into `proven`, debt down or level.
//! - `edge` has no direction. Classifying a site as an edge is not progress and
//!   un-classifying it is not regression; both are a change somebody writes down,
//!   and a site that leaves the edge column lands in the debt columns, where the
//!   debt rules apply to it.
//!
//! The pin stores cells and not sites, so the counter sees a cell move and not which
//! function moved it: two functions swapping columns inside one crate are a cell that
//! did not move. That is the same trade `CLAIM_PIN` records, and the per-crate rows
//! narrow it to one crate rather than the whole tree.
//!
//! What the counter cannot check is the truth of an edge row: whether a value
//! really depends on the disk is a reading of the code, and the counter only
//! checks that the site exists, that the kind is one of the six, that the reason is
//! a sentence, and that the site was in the debt columns. `--candidates` prints
//! every function whose body carries a token from that list and which no row has
//! classified yet, which is the queue that keeps the table honest: a site left out
//! of it stays in the debt columns, so an unclassified edge overstates the debt and
//! never understates it.
//!
//! ```text
//! cargo xtask trust                 the matrix against the pin
//! cargo xtask trust --check         the five directions, refused
//! cargo xtask trust --write         record the matrix as the new pin
//! cargo xtask trust --candidates    the functions a token reaches and no row covers
//! cargo xtask trust --self-test     the five states, the transition table and the three
//!                                   tables, on a site list and a tree forged for them
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::claims::{self, Column, SurfaceSite};

const MATRIX: &str = "gates/trust/matrix.tsv";
const EDGES: &str = "gates/trust/edges.tsv";
/// The checks that fire only when their caller breaks an invariant the type does not carry.
/// A guard row moves no cell in the matrix: it is here so the check is not deleted a year
/// later as dead code.
const GUARDS: &str = "gates/trust/guards.tsv";
/// The casts gate's own list, read for a reference number and nothing else.
const CASTS: &str = "gates/laws/casts.txt";
const CONTRACTS: &str = "gates/contracts.tsv";
const USAGE: &str =
    "usage: cargo xtask trust [--check | --write | --candidates | --units] [--root DIR] | \
     --self-test";

/// The five states, in the order every row prints them.
/// The six columns of the table, in order. There are still five states, and the measured
/// one is printed as its two kinds: the six columns add up to `functions`, and the two
/// measured columns add up to the measured state.
const STATES: [&str; 6] = [
    "proven",
    "measured-number",
    "measured-class",
    "named",
    "unnamed",
    "edge",
];

/// The outside things a site's value can depend on, and the closed list a row's
/// kind has to come from. The definitions are written in the header of
/// `gates/trust/edges.tsv`, where a person writing a row reads them; a word outside
/// this list is a kind nobody defined, and it is refused rather than counted,
/// because a vocabulary that grows by use is a vocabulary that stops meaning
/// anything.
const KINDS: [&str; 6] = ["file", "net", "time", "os", "gpu", "threads"];

/// The kinds a guard row can state: `index` reads a position the type does not bound,
/// `alloc` copies where the signature promises no copy, `cast` narrows a value, and `shape`
/// relies on the shape of a body rather than on a type.
const GUARD_KINDS: [&str; 4] = ["index", "alloc", "cast", "shape"];

/// The tokens `--candidates` looks for. They are a work queue, not a
/// classification: a token in a function that only prints a trace does not move the
/// value the function returns, and that is a decision a person writes as a row or
/// leaves as debt.
const TOKENS: [&str; 10] = [
    "std::fs::",
    "File::open",
    "SystemTime::now",
    "Instant::now",
    "std::thread::",
    "thread::spawn",
    "env::var",
    "process::id",
    "TcpStream",
    "std::net::",
];

/// One row of the matrix.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Counts {
    functions: usize,
    /// The places a sentence would have to be written to name the `unnamed` column, which
    /// is work and not knowledge: `(file, type)` for a method and `(file, "")` for a free
    /// function, counted once each.
    units: usize,
    proven: usize,
    measured_number: usize,
    measured_class: usize,
    named: usize,
    unnamed: usize,
    edge: usize,
}

impl Counts {
    fn cells(&self) -> [usize; 6] {
        [
            self.proven,
            self.measured_number,
            self.measured_class,
            self.named,
            self.unnamed,
            self.edge,
        ]
    }

    fn total(&self) -> usize {
        self.cells().iter().sum()
    }

    fn unknown(&self) -> usize {
        self.named + self.unnamed
    }

    fn bump(&mut self, state: State) {
        self.functions += 1;
        match state {
            State::Proven => self.proven += 1,
            State::Measured(Measured::Number) => self.measured_number += 1,
            State::Measured(Measured::Class) => self.measured_class += 1,
            State::Named => self.named += 1,
            State::Unnamed => self.unnamed += 1,
            State::Edge => self.edge += 1,
        }
    }
}

/// Which of the five a site is. The names are `STATES`, in order.
#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Proven,
    Measured(Measured),
    Named,
    Unnamed,
    Edge,
}

/// Which kind of record makes a site `measured`. A site is one or the other, never both: a
/// number the tree carries and a rule that reads the shape of a body are answers to
/// different questions, and the table prints them in their own columns for that reason.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Measured {
    /// A record that states the bound itself.
    Number,
    /// A rule that reads the shape of the body and states no bound.
    Class,
}

impl State {
    fn name(self) -> &'static str {
        match self {
            State::Proven => "proven",
            State::Measured(_) => "measured",
            State::Named => "named",
            State::Unnamed => "unnamed",
            State::Edge => "edge",
        }
    }
}

/// One row of the edge table, as written.
///
/// `site` is the whole key the row states, kept for the messages; `file` and `name`
/// are what it names, and `ret` is the discriminator when the row carries one. A row
/// is not a decision about a function until `resolve` has found exactly one function
/// it names: a key that cannot tell two functions of one name apart is refused rather
/// than counted on one of them.
struct EdgeRow {
    site: String,
    file: String,
    name: String,
    ret: Option<String>,
    kind: String,
    why: String,
}

/// What `gates/contracts.tsv` says about one function: the three answers a row can
/// give, kept apart because they decide different columns.
#[derive(Clone, Copy, Default)]
struct Row {
    proved: bool,
    /// A `described` row that states a bound: the number is in the row.
    described_number: bool,
    /// A `described` row with no bound: it states a shape, so it is a class rule.
    described_class: bool,
    other: bool,
}

pub fn run(args: &[String]) -> i32 {
    let mut check = false;
    let mut write = false;
    let mut candidates = false;
    let mut list_units = false;
    let mut forge = false;
    let mut root = crate::repo_root().unwrap_or_else(|| PathBuf::from("."));
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--check" => check = true,
            "--write" => write = true,
            "--candidates" => candidates = true,
            "--units" => list_units = true,
            "--self-test" => forge = true,
            "--root" => {
                i += 1;
                match args.get(i) {
                    Some(v) => root = PathBuf::from(v),
                    None => {
                        eprintln!("{USAGE}");
                        return 2;
                    }
                }
            }
            other => {
                eprintln!("trust: unknown argument `{other}`");
                eprintln!("{USAGE}");
                return 2;
            }
        }
        i += 1;
    }
    if forge {
        return self_test();
    }
    if [check, write, candidates, list_units].iter().filter(|on| **on).count() > 1 {
        eprintln!(
            "trust: --check, --write, --candidates and --units are four different runs; one at a \
             time"
        );
        eprintln!("{USAGE}");
        return 2;
    }
    let sites = match claims::surface_sites(&root) {
        Ok(sites) => sites,
        Err(why) => {
            eprintln!("trust: {why}");
            return 2;
        }
    };
    let edges = match read_edges(&root) {
        Ok(edges) => edges,
        Err(why) => {
            eprintln!("{why}");
            return 2;
        }
    };
    let resolved = match resolve(&sites, &edges, EDGES) {
        Ok(resolved) => resolved,
        Err(why) => {
            eprintln!("{why}");
            return 1;
        }
    };
    let guards = match read_guards(&root) {
        Ok(guards) => guards,
        Err(why) => {
            eprintln!("{why}");
            return 2;
        }
    };
    let guard_sites = match resolve(&sites, &guards, GUARDS) {
        Ok(guard_sites) => guard_sites,
        Err(why) => {
            eprintln!("{why}");
            return 1;
        }
    };
    for (file, name) in guard_sites.keys() {
        if resolved.contains_key(&(file.clone(), name.clone())) {
            eprintln!(
                "trust: {file}::{name} has a row in {EDGES} and a row in {GUARDS}; a site has one \
                 record, and an edge row already says the value depends on something outside it"
            );
            return 1;
        }
    }
    if candidates {
        return match print_candidates(&root, &sites, &resolved) {
            Ok(()) => 0,
            Err(why) => {
                eprintln!("trust: {why}");
                2
            }
        };
    }
    let rows = match read_contracts(&root) {
        Ok(rows) => rows,
        Err(why) => {
            eprintln!("{why}");
            return 2;
        }
    };
    let Tally { counts, covered, units } = match tally(&sites, &rows, &edges, &resolved) {
        Ok(pair) => pair,
        Err(why) => {
            eprintln!("{why}");
            return 1;
        }
    };
    let pin = match read_matrix(&root) {
        Ok(pin) => pin,
        Err(why) => {
            eprintln!("{why}");
            return 2;
        }
    };
    if list_units {
        print_units(&units);
        return 0;
    }
    print_matrix(&counts, &pin, &edges, &covered);
    println!(
        "trust: {} guard rows cover {} sites; a guard fires only when its caller breaks an \
         invariant the type does not carry, so it is recorded in {GUARDS} rather than deleted as \
         dead code, and it moves no cell above",
        guards.len(),
        guard_sites.len()
    );
    let casts = crate::casts::read_rows(&root.join(CASTS)).len();
    println!(
        "trust: for reference, not counted here: {casts} cast sites in {CASTS} and {} clippy sites \
         against CLIPPY_PIN. They ask whether a conversion is safe, which is a different question \
         from whether a function's behaviour is known, so they move no cell above and the two \
         ratios ignore them",
        crate::gates::CLIPPY_PIN
    );
    if write {
        return match write_matrix(&root, &counts) {
            Ok(()) => {
                println!("trust: {} rows written, which are the pin from here", counts.len());
                0
            }
            Err(why) => {
                eprintln!("{why}");
                2
            }
        };
    }
    if check {
        let lines = verdict(&counts, &pin);
        if lines.is_empty() {
            println!("trust: every cell is where the pin says, or further in the right direction");
            return 0;
        }
        for line in lines {
            eprintln!("{line}");
        }
        return 1;
    }
    0
}

/// Which function each edge row is about, or the sentence that says why it cannot be
/// told.
///
/// A row is keyed by `path::function`, and a file that defines one name more than once
/// - `tcp.rs` has a `new` that takes a clock reading and a `new` that wraps a reader -
///   is where a key stops being an answer. The rule is the one this counter exists for:
///   a row that cannot say which function it is about is refused, not counted on the
///   first one or on all of them. A file that defines one name twice needs a
///   discriminator, `path::function -> <the return type>`, and the type is what the
///   signature writes.
///
/// The refusal is loud in every direction: a row that names no function, a
/// discriminator that names none, a key that still names several, and two rows that
/// land on one function.
fn resolve(
    sites: &[SurfaceSite],
    rows: &[EdgeRow],
    table: &str,
) -> Result<BTreeMap<(String, String), usize>, String> {
    let mut by_name: BTreeMap<(&str, &str), Vec<&SurfaceSite>> = BTreeMap::new();
    for site in sites {
        by_name
            .entry((site.file.as_str(), site.name.as_str()))
            .or_default()
            .push(site);
    }
    let mut out: BTreeMap<(String, String), usize> = BTreeMap::new();
    for (index, row) in rows.iter().enumerate() {
        let found = by_name
            .get(&(row.file.as_str(), row.name.as_str()))
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if found.is_empty() {
            return Err(format!(
                "{table} names `{}` and no function of that name is in the surface; a row that \
                 names nothing is a record that stopped being true",
                row.site
            ));
        }
        let matching: Vec<&SurfaceSite> = match &row.ret {
            Some(ret) => found
                .iter()
                .copied()
                .filter(|site| site.ret.as_deref() == Some(ret.as_str()))
                .collect(),
            None => found.to_vec(),
        };
        let site = match matching.len() {
            1 => matching[0],
            0 => {
                return Err(format!(
                    "{table}: `{}` names no function: nothing called `{}` in {} returns that, and a \
                     key that names nothing is not a row",
                    row.site, row.name, row.file
                ));
            }
            count => {
                return Err(format!(
                    "{table}: `{}` is {count} functions and the row does not say which; a file that \
                     defines one name more than once needs a discriminator, \
                     `path::function -> <the return type>`, and a row that cannot say which \
                     function it is about is refused rather than counted on one of them",
                    row.site
                ));
            }
        };
        let key = (site.file.clone(), site.name.clone());
        if out.insert(key, index).is_some() {
            return Err(format!(
                "{table}: `{}` is a second row for one function; a site has one record, and two \
                 for one site is two answers",
                row.site
            ));
        }
    }
    Ok(out)
}

/// The matrix, and how many sites each edge row covered.
///
/// A row is keyed by `path::function`, and a file that defines one name twice - the
/// four platform arms of one `fill`, a trait impl beside its inherent method - gives
/// the row every one of them. That is counted and printed rather than refused,
/// because refusing it would leave the platform arms of the random source in the
/// debt column, and printing the count is what lets a reviewer check the row.
fn tally(
    sites: &[SurfaceSite],
    rows: &BTreeMap<(String, String), Row>,
    edges: &[EdgeRow],
    resolved: &BTreeMap<(String, String), usize>,
) -> Result<Tally, String> {
    let mut counts: BTreeMap<String, Counts> = BTreeMap::new();
    let mut units: BTreeMap<String, BTreeMap<(String, String), usize>> = BTreeMap::new();
    let mut covered: BTreeSet<(String, String)> = BTreeSet::new();
    for site in sites {
        let key = (site.file.clone(), site.name.clone());
        let edge = resolved.get(&key).map(|index| &edges[*index]);
        let state = state_of(site, rows.get(&key), edge)?;
        if state == State::Edge {
            covered.insert(key);
        }
        if matches!(state, State::Named | State::Unnamed) {
            // A unit is where a sentence would be written: the type whose `impl` block
            // holds the function, or the file itself for a free function.
            let unit = (site.file.clone(), site.unit.clone().unwrap_or_default());
            *units
                .entry(claims::group_of(&site.file))
                .or_default()
                .entry(unit)
                .or_insert(0) += 1;
        }
        counts.entry(claims::group_of(&site.file)).or_default().bump(state);
    }
    for (crate_name, map) in &units {
        counts.entry(crate_name.clone()).or_default().units = map.len();
    }
    Ok(Tally { counts, covered, units })
}

/// The matrix and the sites the edge rows cover.
struct Tally {
    counts: BTreeMap<String, Counts>,
    covered: BTreeSet<(String, String)>,
    /// Every unit the `units` column adds up, with the debt functions it holds. Printed by
    /// `--units`, because a count nobody can list is a count nobody can check.
    units: BTreeMap<String, BTreeMap<(String, String), usize>>,
}

/// Which of the five a site is, in the order the header states.
fn state_of(site: &SurfaceSite, contract: Option<&Row>, edge: Option<&EdgeRow>) -> Result<State, String> {
    let decided = match site.column {
        Column::Proven => State::Proven,
        // A `described:` claim in the code points at a row that states the bound, so it is
        // a number until a row in the table says the bound column is empty.
        Column::Described => State::Measured(Measured::Number),
        Column::Unknown | Column::Marked => State::Named,
        Column::NoReason | Column::Nothing => State::Unnamed,
        Column::Refused => {
            return Err(format!(
                "trust: {}:{} {} carries a claim the tree does not hold up; a matrix over it would \
                 be a count of something nobody can check, so `cargo xtask claims` has to pass first",
                site.file, site.line, site.name
            ));
        }
    };
    let with_contract = match contract {
        Some(row) if row.proved => State::Proven,
        Some(row) if row.described_number => State::Measured(Measured::Number),
        Some(row) if row.described_class => State::Measured(Measured::Class),
        // A row that says no test reaches the site, or that a number is not a
        // bound, is a person having looked. It is not a number, so it lifts an
        // unnamed site to named and leaves a named one where it is.
        Some(row) if row.other && decided == State::Unnamed => State::Named,
        _ => decided,
    };
    if let Some(edge) = edge {
        if matches!(with_contract, State::Proven | State::Measured(_)) {
            return Err(format!(
                "trust: {}::{} is {} and {EDGES} names it as an edge ({}); an edge row pays no \
                 debt, so a site that already carries a number is not one - remove the row, or say \
                 why the number is not a number",
                site.file,
                site.name,
                with_contract.name(),
                edge.kind
            ));
        }
        return Ok(State::Edge);
    }
    Ok(with_contract)
}

/// The edge rows, with the kind and the reason each one states.
fn read_edges(root: &Path) -> Result<Vec<EdgeRow>, String> {
    read_rows(root, EDGES, &KINDS)
}

/// The guard rows, read by the same parser and the same exact-key rule as the edge rows.
fn read_guards(root: &Path) -> Result<Vec<EdgeRow>, String> {
    read_rows(root, GUARDS, &GUARD_KINDS)
}

fn read_rows(root: &Path, table: &str, kinds: &[&str]) -> Result<Vec<EdgeRow>, String> {
    let path = root.join(table);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out: Vec<EdgeRow> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let at = i + 1;
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 3 {
            return Err(format!(
                "{table}:{at}: a row is `site<TAB>kind<TAB>why` and this one has {} columns",
                fields.len()
            ));
        }
        let site = fields[0].trim();
        let (place, ret) = match site.split_once(" -> ") {
            Some((place, ret)) => (place.trim(), Some(ret.trim().to_string())),
            None => (site, None),
        };
        if ret.as_ref().is_some_and(|ret| ret.is_empty()) {
            return Err(format!(
                "{table}:{at}: `{site}` has a `->` and no return type after it; the discriminator is \
                 the type the signature writes, and an empty one names nothing"
            ));
        }
        let Some((file, name)) = place.rsplit_once("::") else {
            return Err(format!("{table}:{at}: `{site}` is not `path::function`"));
        };
        let kind = fields[1].trim();
        if !kinds.contains(&kind) {
            return Err(format!(
                "{table}:{at}: `{kind}` is not one of {}; a kind nobody defined is a word, not a \
                 class",
                kinds.join(", ")
            ));
        }
        let why = fields[2].trim();
        if !claims::reason_is_specific(why) {
            return Err(format!(
                "{table}:{at}: the reason states nothing a reader can check; say which outside \
                 thing the value depends on and how it reaches the result"
            ));
        }
        if out.iter().any(|row| row.site == site) {
            return Err(format!(
                "{table}:{at}: `{site}` has a row already; a site has one record, and two rows for \
                 one site is two answers"
            ));
        }
        out.push(EdgeRow {
            site: site.to_string(),
            file: file.to_string(),
            name: name.to_string(),
            ret,
            kind: kind.to_string(),
            why: why.to_string(),
        });
    }
    Ok(out)
}

/// What `gates/contracts.tsv` says about each function it names.
fn read_contracts(root: &Path) -> Result<BTreeMap<(String, String), Row>, String> {
    let path = root.join(CONTRACTS);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out: BTreeMap<(String, String), Row> = BTreeMap::new();
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() < 7 {
            continue;
        }
        let Some((file, name)) = fields[0].rsplit_once("::") else {
            continue;
        };
        let row = out.entry((file.to_string(), name.to_string())).or_default();
        match fields[6].trim() {
            "proved" => row.proved = true,
            // A `described` row that states a bound carries a number, and one that leaves
            // the bound columns empty states a shape and no number. The kind is read from
            // the row rather than declared beside it, so the two cannot disagree.
            "described" => {
                let bound = fields.get(2).is_some_and(|field| field.trim().parse::<u64>().is_ok());
                if bound {
                    row.described_number = true;
                } else {
                    row.described_class = true;
                }
            }
            // `exception` says a number is not a bound at all, so it covers
            // nothing: the function still has to say something of its own.
            "exception" => {}
            _ => row.other = true,
        }
    }
    Ok(out)
}

/// The pin: every cell of every crate, as the last run recorded it.
fn read_matrix(root: &Path) -> Result<BTreeMap<String, Counts>, String> {
    let path = root.join(MATRIX);
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = BTreeMap::new();
    for (i, line) in text.lines().enumerate() {
        let at = i + 1;
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 9 {
            return Err(format!(
                "{MATRIX}:{at}: a row is `crate` and eight counts, and this one has {} columns; a \
                 pin written before the measured column was split has six and is not readable \
                 here, because guessing which column a number was in is how a counter starts \
                 lying",
                fields.len()
            ));
        }
        let mut numbers = [0usize; 8];
        for (slot, field) in numbers.iter_mut().zip(fields.iter().skip(1)) {
            *slot = field.trim().parse::<usize>().map_err(|e| {
                format!("{MATRIX}:{at}: `{field}` is not a count: {e}")
            })?;
        }
        let counts = Counts {
            functions: numbers[0],
            units: numbers[1],
            proven: numbers[2],
            measured_number: numbers[3],
            measured_class: numbers[4],
            named: numbers[5],
            unnamed: numbers[6],
            edge: numbers[7],
        };
        out.insert(fields[0].to_string(), counts);
    }
    Ok(out)
}

fn write_matrix(root: &Path, counts: &BTreeMap<String, Counts>) -> Result<(), String> {
    let path = root.join(MATRIX);
    let mut text = String::new();
    text.push_str(
        "# The trust counter's pin: every cell of the matrix, one row per crate.\n\
         #\n\
         # `cargo xtask trust --write` writes this file from the tree and `cargo xtask trust\n\
         # --check` reads it. A cell that moved the wrong way is refused in both directions:\n\
         # `proven` and `measured` may not fall - a proof or a measurement that stopped holding\n\
         # is a regression - and `named` and `unnamed` may not rise, because those two are the\n\
         # debt. `edge` has no direction: classifying a site as an edge is not progress and\n\
         # un-classifying it is not regression, and both are a change somebody writes down.\n\
         #\n\
         # crate<TAB>functions<TAB>units<TAB>proven<TAB>measured-number<TAB>measured-class<TAB>named<TAB>unnamed<TAB>edge\n\
         #\n\
         # `units` is the work of naming the `unnamed` column rather than a count of\n\
         # knowledge: one unit is a `(file, type)` pair, with every `impl` block for one type\n\
         # in one file counted once, plus one unit for each file that holds a free function.\n\
         # It may not rise, because it is work.\n\
         #\n\
         # `measured` is two columns and they are never added together: `measured-number` is a\n\
         # record that states the bound, and `measured-class` is a rule that reads the shape of\n\
         # a body and states no bound. The two add up to the measured state, which is one of\n\
         # the five, and the table prints it apart so a shape rule cannot hide among numbers.\n\
         #\n\
         # This file had six columns before that split, and the reader refuses any other number\n\
         # of columns rather than guessing which column a number was in. The break is\n\
         # deliberate and taken once.\n\
         #\n\
         # The six state counts of a row add up to its `functions`, and the counter refuses a\n\
         # tree where they do not: a hole in the classification is a site in no column.\n\
         #\n\
         # A crate with no function in the input surface has no row. `cargo xtask claims`\n\
         # prints the in-or-out decision for every workspace member.\n",
    );
    for (crate_name, c) in counts {
        text.push_str(&format!(
            "{crate_name}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            c.functions,
            c.units,
            c.proven,
            c.measured_number,
            c.measured_class,
            c.named,
            c.unnamed,
            c.edge
        ));
    }
    if let Some(parent) = path.parent()
        && let Err(e) = std::fs::create_dir_all(parent)
    {
        return Err(format!("{}: {e}", parent.display()));
    }
    std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))
}

/// The table, with each cell's change against the pin.
fn print_matrix(
    counts: &BTreeMap<String, Counts>,
    pin: &BTreeMap<String, Counts>,
    edges: &[EdgeRow],
    covered: &BTreeSet<(String, String)>,
) {
    let functions: usize = counts.values().map(|c| c.functions).sum();
    println!(
        "trust: the input surface: {functions} functions over {} crates, against {MATRIX}",
        counts.len()
    );
    println!(
        "trust: a cell is `now (change since the pin)`; `=` is no change, `new` is a crate the pin \
         has no row for"
    );
    print!("trust: {:<18}{:>11}{:>9}", "crate", "functions", "units");
    for state in STATES {
        print!("{state:>17}");
    }
    println!();
    let mut total = Counts::default();
    for (crate_name, now) in counts {
        print!("trust: {crate_name:<18}");
        let before = pin.get(crate_name);
        let change = |now: usize, before: Option<usize>| match before {
            Some(before) => delta(now, before),
            None => "new".to_string(),
        };
        print!(
            "{:>11}",
            format!("{} ({})", now.functions, change(now.functions, before.map(|b| b.functions)))
        );
        print!(
            "{:>9}",
            format!("{} ({})", now.units, change(now.units, before.map(|b| b.units)))
        );
        for (i, cell) in now.cells().iter().enumerate() {
            print!("{:>17}", format!("{cell} ({})", change(*cell, before.map(|b| b.cells()[i]))));
        }
        println!();
        total.functions += now.functions;
        total.units += now.units;
        total.proven += now.proven;
        total.measured_number += now.measured_number;
        total.measured_class += now.measured_class;
        total.named += now.named;
        total.unnamed += now.unnamed;
        total.edge += now.edge;
    }
    let pinned = pinned_total(pin);
    let total_change = |now: usize, before: usize| {
        if pin.is_empty() {
            "new".to_string()
        } else {
            delta(now, before)
        }
    };
    print!("trust: {:<18}", "TOTAL");
    print!(
        "{:>11}",
        format!("{} ({})", total.functions, total_change(total.functions, pinned.functions))
    );
    print!("{:>9}", format!("{} ({})", total.units, total_change(total.units, pinned.units)));
    for (i, cell) in total.cells().iter().enumerate() {
        print!("{:>17}", format!("{cell} ({})", total_change(*cell, pinned.cells()[i])));
    }
    println!();
    let unknown_change = if pin.is_empty() {
        "new".to_string()
    } else {
        delta(total.unknown(), pinned.unknown())
    };
    let edge_rose = total.edge.saturating_sub(pinned.edge);
    let unknown_fell_by = pinned.unknown().saturating_sub(total.unknown());
    let note = if !pin.is_empty() && edge_rose > 0 && unknown_fell_by == edge_rose {
        format!(
            "; the fall is the edge column's rise of {edge_rose}, which is a classification and not \
             work"
        )
    } else {
        String::new()
    };
    println!(
        "trust: unknown (named + unnamed): {} ({unknown_change}){note}; this is the number that has \
         to reach zero",
        total.unknown()
    );
    println!(
        "trust: units, the work of naming that column: {} ({}); a unit is one `(file, type)` plus \
         one per file that holds a free function, and it is work rather than knowledge",
        total.units,
        total_change(total.units, pinned.units)
    );
    let by_number = total.proven + total.measured_number;
    if total.measured_number == 0 {
        println!(
            "trust: proofs that replaced measurements by number: n/a; measured-number is 0, so this \
             ratio has no denominator yet - a proof can only have replaced a measurement that was \
             there"
        );
    } else {
        println!(
            "trust: proofs that replaced measurements by number: {} of {} ({}%); {} measured by a \
             number, and this is the ratio that has to rise",
            total.proven,
            by_number,
            100 * total.proven / by_number,
            total.measured_number
        );
    }
    let by_class = total.proven + total.measured_class;
    if total.measured_class == 0 {
        println!(
            "trust: proofs that replaced measurements by a class rule: n/a; measured-class is 0, so \
             this ratio has no denominator yet, and a rule that reads shape is not a number"
        );
    } else {
        println!(
            "trust: proofs that replaced measurements by a class rule: {} of {} ({}%); {} measured \
             by a rule that reads the shape of a body, and that is not a number",
            total.proven,
            by_class,
            100 * total.proven / by_class,
            total.measured_class
        );
    }
    let mut by_kind: BTreeMap<&str, usize> = BTreeMap::new();
    for edge in edges {
        *by_kind.entry(edge.kind.as_str()).or_insert(0) += 1;
    }
    let kinds: Vec<String> = by_kind
        .iter()
        .map(|(kind, rows)| format!("{rows} {kind}"))
        .collect();
    println!(
        "trust: {} edge rows cover {} sites: {}",
        edges.len(),
        covered.len(),
        kinds.join(", ")
    );
}

fn pinned_total(pin: &BTreeMap<String, Counts>) -> Counts {
    let mut total = Counts::default();
    for c in pin.values() {
        total.functions += c.functions;
        total.units += c.units;
        total.proven += c.proven;
        total.measured_number += c.measured_number;
        total.measured_class += c.measured_class;
        total.named += c.named;
        total.unnamed += c.unnamed;
        total.edge += c.edge;
    }
    total
}

fn delta(now: usize, before: usize) -> String {
    if now == before {
        "=".to_string()
    } else if now > before {
        format!("+{}", now - before)
    } else {
        format!("-{}", before - now)
    }
}

/// The five directions, refused in both of them.
fn verdict(counts: &BTreeMap<String, Counts>, pin: &BTreeMap<String, Counts>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for (crate_name, now) in counts {
        let Some(before) = pin.get(crate_name) else {
            out.push(format!(
                "trust: {crate_name} has no row in {MATRIX}; a crate that arrived is a decision, so \
                 run `cargo xtask trust --write` and put the row in the change that added it"
            ));
            continue;
        };
        if before.total() != before.functions {
            out.push(format!(
                "trust: the pin's row for {crate_name} has {} functions and six columns that add \
                 up to {}; every function is in exactly one column, so a row that does not add up is \
                 a hole, and a hole is refused rather than put in a column of its own",
                before.functions,
                before.total()
            ));
        }
        if now.proven < before.proven {
            out.push(format!(
                "trust: {crate_name} proven fell from {} to {}; a proof that stopped holding is a \
                 regression, and `proven` to `measured` is the one movement this counter refuses \
                 outright - the repair is the proof, not the pin",
                before.proven, now.proven
            ));
        }
        // `measured` may fall only by becoming `proven`, which is the movement the
        // counter exists to see. That is the same statement as this one: the set of
        // sites that carry a number does not shrink.
        let numbered_now = now.proven + now.measured_number + now.measured_class;
        let numbered_before = before.proven + before.measured_number + before.measured_class;
        if numbered_now < numbered_before {
            out.push(format!(
                "trust: {crate_name} has {numbered_now} sites with a number where the pin has \
                 {numbered_before}; a measurement that stopped holding is a regression, and the one \
                 way `measured` may fall is by rising into `proven`",
            ));
        }
        if now.units > before.units {
            out.push(format!(
                "trust: {crate_name} units rose from {} to {}; a unit is the work of naming the \
                 debt, so a new one says a new place needs a sentence",
                before.units, now.units
            ));
        }
        if now.named > before.named {
            out.push(format!(
                "trust: {crate_name} named and not measured rose from {} to {}; that column is \
                 debt, and a new site there says something and measures nothing",
                before.named, now.named
            ));
        }
        if now.unnamed > before.unnamed {
            out.push(format!(
                "trust: {crate_name} unnamed rose from {} to {}; every function in the surface owes \
                 a `claim!`, a `no-claim:` reason, a contract row, or an edge row",
                before.unnamed, now.unnamed
            ));
        }
    }
    for crate_name in pin.keys() {
        if !counts.contains_key(crate_name) {
            out.push(format!(
                "trust: {crate_name} is in {MATRIX} and has no function in the surface any more; the \
                 pin and the tree disagree, so run `cargo xtask trust --write`"
            ));
        }
    }
    out
}

/// The unit table: one row per `(file, type)` and how many debt functions it holds.
///
/// This is what the `units` column adds up. It is printed rather than described because a
/// change to the scan has to be checked against a list, not against a sentence about one.
fn print_units(units: &BTreeMap<String, BTreeMap<(String, String), usize>>) {
    let total: usize = units.values().map(|map| map.len()).sum();
    let functions: usize = units.values().flat_map(|map| map.values()).sum();
    println!(
        "trust: {total} units holding {functions} functions, one row per `(file, type)` and one \
         per file that holds a free function"
    );
    for (crate_name, map) in units {
        for ((file, ty), count) in map {
            let ty = if ty.is_empty() { "-" } else { ty.as_str() };
            println!("units: {crate_name}\t{file}\t{ty}\t{count}");
        }
    }
}

/// Every function whose body carries one of the tokens and which no edge row
/// covers. This is the work queue, not a verdict: a token in a function that only
/// prints a trace does not move the value it returns.
fn print_candidates(
    root: &Path,
    sites: &[SurfaceSite],
    resolved: &BTreeMap<(String, String), usize>,
) -> Result<(), String> {
    let mut by_file: BTreeMap<&str, Vec<&SurfaceSite>> = BTreeMap::new();
    for site in sites {
        by_file.entry(site.file.as_str()).or_default().push(site);
    }
    let mut seen: BTreeMap<(&str, &str), (usize, &str)> = BTreeMap::new();
    for (file, in_file) in &by_file {
        let text = std::fs::read_to_string(root.join(*file)).map_err(|e| format!("{file}: {e}"))?;
        for (i, line) in text.lines().enumerate() {
            let Some(token) = TOKENS.iter().find(|t| line.contains(*t)).copied() else {
                continue;
            };
            let at = i + 1;
            let owner = in_file.iter().rev().find(|site| site.line <= at);
            let Some(owner) = owner else { continue };
            if resolved.contains_key(&(owner.file.clone(), owner.name.clone())) {
                continue;
            }
            seen.entry((owner.file.as_str(), owner.name.as_str()))
                .or_insert((at, token));
        }
    }
    for ((file, name), (at, token)) in &seen {
        println!("trust:   {file}:{at} `{token}` {name}");
    }
    println!(
        "trust: {} functions carry a token and no edge row; each one is a reading, and a row needs \
         the kind and the sentence that says how the value depends on it",
        seen.len()
    );
    Ok(())
}

// ------------------------------------------------------------- the self-test

/// The file every forged site is in: a crate that is in the surface, so the crate
/// name the tally groups by is the one a real tree would print.
const FORGED_FILE: &str = "crates/sigha-formats/src/forged.rs";

fn forged_key(name: &str) -> (String, String) {
    (FORGED_FILE.to_string(), name.to_string())
}

fn forged_site(name: &str, column: Column) -> SurfaceSite {
    forged_site_ret(name, column, None)
}

fn forged_site_ret(name: &str, column: Column, ret: Option<&str>) -> SurfaceSite {
    SurfaceSite {
        file: FORGED_FILE.to_string(),
        name: name.to_string(),
        line: 1,
        column,
        ret: ret.map(str::to_string),
        unit: None,
    }
}

fn forged_row(name: &str, ret: Option<&str>, kind: &str, why: &str) -> EdgeRow {
    let site = match ret {
        Some(ret) => format!("{FORGED_FILE}::{name} -> {ret}"),
        None => format!("{FORGED_FILE}::{name}"),
    };
    EdgeRow {
        site,
        file: FORGED_FILE.to_string(),
        name: name.to_string(),
        ret: ret.map(str::to_string),
        kind: kind.to_string(),
        why: why.to_string(),
    }
}

fn forged_file(root: &Path, rel: &str, text: &str) -> Result<(), String> {
    let path = root.join(rel);
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))
}

/// The five states, the transition table and the three tables, on a site list and a
/// tree forged for them.
///
/// A counter that has never refused anything is a sentence. Every rule the header
/// states is driven here by the input that must fail it: a site the scan refused, an
/// edge row on a site that already carries a number, an edge row that names nothing,
/// a kind nobody defined, a reason that says nothing, two rows for one site, a pin
/// row that does not add up, and each of the five movements in both directions.
///
/// The site list is built here rather than read from a forged crate tree because the
/// claim under test is this module's: that every site lands in exactly one of the
/// five columns, and that the movement rules refuse the four regressions. What turns
/// source text into a `Column` is `cargo xtask claims --self-test`, which forges the
/// tree for that half.
fn self_test() -> i32 {
    let root = std::env::temp_dir().join(format!("xtask-trust-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let mut checks: Vec<(bool, String)> = Vec::new();
    {
        let mut check = |ok: bool, what: &str| checks.push((ok, what.to_string()));

        // --- one site per state, and the four ways a site can be decided
        let mut rows: BTreeMap<(String, String), Row> = BTreeMap::new();
        rows.insert(forged_key("proved_by_row"), Row { proved: true, ..Row::default() });
        rows.insert(forged_key("measured_by_row"), Row { described_number: true, ..Row::default() });
        rows.insert(forged_key("named_by_row"), Row { other: true, ..Row::default() });
        rows.insert(forged_key("exception_row"), Row::default());
        let edges = vec![
            forged_row(
                "reads_a_file",
                None,
                "file",
                "the value it returns is the bytes at the path it opens",
            ),
            forged_row(
                "marked_and_an_edge",
                None,
                "time",
                "the value it returns is the clock reading it takes",
            ),
        ];
        let sites = vec![
            forged_site("proved_by_claim", Column::Proven),
            forged_site("measured_by_claim", Column::Described),
            forged_site("named_by_claim", Column::Unknown),
            forged_site("named_by_marker", Column::Marked),
            forged_site("silent", Column::Nothing),
            forged_site("empty_marker", Column::NoReason),
            forged_site("proved_by_row", Column::Nothing),
            forged_site("measured_by_row", Column::Nothing),
            forged_site("named_by_row", Column::Nothing),
            forged_site("exception_row", Column::Nothing),
            forged_site("reads_a_file", Column::Nothing),
            forged_site("marked_and_an_edge", Column::Marked),
        ];
        let nothing: BTreeMap<(String, String), usize> = BTreeMap::new();
        let refused = tally(&[forged_site("refused", Column::Refused)], &rows, &edges, &nothing);
        check(
            refused.is_err(),
            "a site the claims scan refused stops the counter instead of landing in a column",
        );
        check(
            refused.as_ref().err().is_some_and(|why| why.contains("does not hold up")),
            "and the refusal says the claim does not hold up rather than naming a column",
        );
        let resolved = match resolve(&sites, &edges, EDGES) {
            Ok(resolved) => resolved,
            Err(why) => {
                eprintln!("trust --self-test: the forged edge rows did not resolve: {why}");
                return 1;
            }
        };
        let forged = match tally(&sites, &rows, &edges, &resolved) {
            Ok(tally) => tally,
            Err(why) => {
                eprintln!("trust --self-test: the forged site list did not tally: {why}");
                return 1;
            }
        };
        let c = forged.counts.get("crates/sigha-formats").copied().unwrap_or_default();
        check(c.functions == 12, "the forged list has twelve functions in one crate");
        check(
            c.total() == c.functions,
            "and the five columns add up to the function count, which is totality",
        );
        check(
            c.proven == 2
                && c.measured_number == 2
                && c.measured_class == 0
                && c.named == 3
                && c.unnamed == 3
                && c.edge == 2,
            "each state has the sites forged for it: two proven, two measured by a number, three named, three unnamed, two edge",
        );
        check(
            c.units == 1,
            "and twelve free functions in one file are one unit, because a unit is a place to write a sentence rather than a function",
        );
        check(
            forged.covered.len() == 2,
            "and the two edge rows cover one site each, so no site is counted in two columns",
        );
        check(
            c.unnamed == 3,
            "an `exception` row covers nothing, an empty marker is silence, and a bare function is unnamed",
        );

        // --- an edge row pays no debt
        let one = [forged_site("proved_by_claim", Column::Proven)];
        let paid = tally(&one, &rows, &[], &nothing);
        let carried = [forged_row(
            "proved_by_claim",
            None,
            "file",
            "the value it returns is the bytes at the path it opens",
        )];
        let refused_edge = match resolve(&one, &carried, EDGES) {
            Ok(resolved) => tally(&one, &rows, &carried, &resolved),
            Err(why) => Err(why),
        };
        check(paid.is_ok(), "a proven site with no edge row is a proven site");
        check(
            refused_edge
                .as_ref()
                .err()
                .is_some_and(|why| why.contains("pays no debt")),
            "an edge row on a proven site is refused, because there is no debt there to pay",
        );
        // --- a row nothing matched is a record that stopped being true
        let dead = resolve(&[forged_site("silent", Column::Nothing)], &edges, EDGES);
        check(
            dead.as_ref().err().is_some_and(|why| why.contains("names nothing")),
            "an edge row that names no function in the surface is refused",
        );

        // --- a key that cannot tell two functions apart
        let twins = vec![
            forged_site_ret("new", Column::Nothing, Some("Deadline")),
            forged_site_ret("new", Column::Nothing, Some("Buf<S>")),
        ];
        let bare = [forged_row(
            "new",
            None,
            "time",
            "the deadline it returns starts at the clock reading it takes",
        )];
        check(
            resolve(&twins, &bare, EDGES)
                .as_ref()
                .err()
                .is_some_and(|why| why.contains("does not say which")),
            "a row whose name is two functions in one file is refused instead of counted on one of them",
        );
        let named = [forged_row(
            "new",
            Some("Deadline"),
            "time",
            "the deadline it returns starts at the clock reading it takes",
        )];
        check(
            resolve(&twins, &named, EDGES).is_ok_and(|resolved| resolved.len() == 1),
            "and a discriminator that names one of them resolves to that one",
        );
        let wrong = [forged_row(
            "new",
            Some("Duration"),
            "time",
            "the deadline it returns starts at the clock reading it takes",
        )];
        check(
            resolve(&twins, &wrong, EDGES)
                .as_ref()
                .err()
                .is_some_and(|why| why.contains("names no function")),
            "a discriminator that matches neither is refused",
        );
        let stale = [forged_row(
            "reads_a_file",
            Some("Deadline"),
            "file",
            "the value it returns is the bytes at the path it opens",
        )];
        check(
            resolve(&sites, &stale, EDGES)
                .as_ref()
                .err()
                .is_some_and(|why| why.contains("names no function")),
            "and a discriminator on a name the file defines once still has to match the type it writes",
        );
        let twice = [
            forged_row(
                "reads_a_file",
                None,
                "file",
                "the value it returns is the bytes at the path it opens",
            ),
            forged_row(
                "reads_a_file",
                None,
                "file",
                "the value it returns is the bytes at the path it opens",
            ),
        ];
        check(
            resolve(&sites, &twice, EDGES)
                .as_ref()
                .err()
                .is_some_and(|why| why.contains("second row")),
            "two rows that land on one function are refused",
        );

        // --- the edge table: kinds, reasons, and one record per site
        let good = format!("{FORGED_FILE}::reads_a_file\tfile\tthe value it returns is the bytes at the path\n");
        if let Err(why) = forged_file(&root, EDGES, &good) {
            eprintln!("trust --self-test: {why}");
            return 1;
        }
        let read = read_edges(&root);
        check(
            read.as_ref().is_ok_and(|table| table.len() == 1),
            "a row with a kind from the list and a sentence for a reason reads",
        );
        check(
            read.as_ref()
                .ok()
                .and_then(|table| {
                    let (file, name) = forged_key("reads_a_file");
                    table
                        .iter()
                        .find(|row| row.file == file && row.name == name)
                })
                .is_some_and(|edge| edge.kind == "file" && !edge.why.is_empty()),
            "and the kind and the reason are what the row says",
        );
        let bad_kind = format!("{FORGED_FILE}::reads_a_file\tdisk\tthe value it returns is the bytes at the path\n");
        let bad_reason = format!("{FORGED_FILE}::reads_a_file\tfile\ttodo\n");
        let twice = format!(
            "{FORGED_FILE}::reads_a_file\tfile\tthe value it returns is the bytes at the path\n\
             {FORGED_FILE}::reads_a_file\tnet\tthe value it returns is what came back\n"
        );
        let no_name = "src/nowhere.rs\tfile\tthe value it returns is the bytes at the path\n".to_string();
        for (text, what, needle) in [
            (bad_kind, "a kind nobody defined is refused", "not one of"),
            (bad_reason, "a reason that says nothing is refused", "states nothing"),
            (twice, "two rows for one site are refused", "has a row already"),
            (no_name, "a row that is not `path::function` is refused", "is not `path::function`"),
        ] {
            if let Err(why) = forged_file(&root, EDGES, &text) {
                eprintln!("trust --self-test: {why}");
                return 1;
            }
            let read_back = read_edges(&root);
            check(
                read_back.as_ref().err().is_some_and(|why| why.contains(needle)),
                what,
            );
        }

        // --- the guards table: a row names one function or it is refused
        let bad_guard = format!(
            "{FORGED_FILE}::no_such_function\tindex\tthe buffer it reads is the one the caller \
             sized\n"
        );
        if let Err(why) = forged_file(&root, GUARDS, &bad_guard) {
            eprintln!("trust --self-test: {why}");
            return 1;
        }
        let named_nothing = match read_guards(&root) {
            Ok(rows) => rows,
            Err(why) => {
                eprintln!("trust --self-test: {why}");
                return 1;
            }
        };
        check(
            resolve(&sites, &named_nothing, GUARDS).is_err(),
            "a guard row that names no function in the surface is refused rather than kept as a comment",
        );

        // --- the contract table: three answers, and the exception covers nothing
        let contracts = format!(
            "{FORGED_FILE}::proved_by_row\t8\t255\tw <= 255\tbounds::cast_fits\tif n > 255 {{\tproved\t\t-\n\
             {FORGED_FILE}::measured_by_row\t8\t255\tw <= 255\tmeasured\tif n > 255 {{\tdescribed\tthe relation is measured\t-\n\
             {FORGED_FILE}::named_by_row\t8\t255\tw <= 255\tmeasured\tif n > 255 {{\tuntestable\tno test reaches it\t-\n\
             {FORGED_FILE}::exception_row\t\t\t\t\tif n > 255 {{\texception\tnot a bound\t-\n"
        );
        if let Err(why) = forged_file(&root, CONTRACTS, &contracts) {
            eprintln!("trust --self-test: {why}");
            return 1;
        }
        let table = read_contracts(&root).unwrap_or_default();
        check(
            table
                .get(&forged_key("proved_by_row"))
                .is_some_and(|row| row.proved && !row.described_number && !row.described_class),
            "a `proved` row is proved and not described",
        );
        check(
            table
                .get(&forged_key("measured_by_row"))
                .is_some_and(|row| row.described_number && !row.proved),
            "a `described` row is measured and not proved",
        );
        check(
            table.get(&forged_key("named_by_row")).is_some_and(|row| row.other),
            "a row that says no test reaches the site is a person having looked, and it is neither number",
        );
        check(
            table.get(&forged_key("exception_row")).is_some_and(|row| {
                !row.proved && !row.described_number && !row.described_class && !row.other
            }),
            "an `exception` row covers nothing, so the function still has to say something of its own",
        );

        // --- the pin: written from the matrix, read back, and the same matrix
        let mut matrix: BTreeMap<String, Counts> = BTreeMap::new();
        matrix.insert(
            "crates/sigha-formats".to_string(),
            Counts {
                functions: 12,
                units: 1,
                proven: 2,
                measured_number: 2,
                measured_class: 0,
                named: 3,
                unnamed: 3,
                edge: 2
            },
        );
        if let Err(why) = write_matrix(&root, &matrix) {
            eprintln!("trust --self-test: {why}");
            return 1;
        }
        check(
            read_matrix(&root).is_ok_and(|back| back == matrix),
            "the matrix written from the tally reads back as the same matrix",
        );
        check(
            verdict(&matrix, &matrix).is_empty(),
            "a tree that did not move passes its own pin",
        );
        let short = "crates/sigha-formats\t12\t1\t2\t2\t0\t3\t3\n";
        if let Err(why) = forged_file(&root, MATRIX, short) {
            eprintln!("trust --self-test: {why}");
            return 1;
        }
        check(
            read_matrix(&root).is_err(),
            "a pin row with seven counts instead of eight is refused rather than read short",
        );
        let mut lopsided = BTreeMap::new();
        lopsided.insert(
            "crates/sigha-formats".to_string(),
            Counts {
                functions: 12,
                units: 1,
                proven: 2,
                measured_number: 2,
                measured_class: 0,
                named: 3,
                unnamed: 2,
                edge: 2
            },
        );
        check(
            verdict(&matrix, &lopsided)
                .iter()
                .any(|line| line.contains("add") && line.contains("up")),
            "a pin row whose columns do not add up is refused, because a hole is not a column",
        );

        // --- the transition table, in both directions
        let base = Counts {
            functions: 100,
            units: 10,
            proven: 10,
            measured_number: 10,
            measured_class: 0,
            named: 10,
            unnamed: 70,
            edge: 0,
        };
        let moved = |proven: usize, measured: usize, named: usize, unnamed: usize, edge: usize| {
            let mut one = BTreeMap::new();
            one.insert(
                "crates/sigha-formats".to_string(),
                Counts {
                    functions: 100,
                    units: 10,
                    proven,
                    measured_number: measured,
                    measured_class: 0,
                    named,
                    unnamed,
                    edge
                },
            );
            let mut pin = BTreeMap::new();
            pin.insert("crates/sigha-formats".to_string(), base);
            verdict(&one, &pin)
        };
        check(
            moved(11, 9, 10, 70, 0).is_empty(),
            "a measurement that became a proof is allowed: measured falls and proven rises",
        );
        check(
            moved(9, 11, 10, 70, 0)
                .iter()
                .any(|line| line.contains("proven fell")),
            "a proof that became a measurement is refused",
        );
        check(
            moved(10, 9, 10, 71, 0)
                .iter()
                .any(|line| line.contains("stopped holding")),
            "a measurement that stopped holding is refused",
        );
        check(
            moved(10, 10, 11, 69, 0)
                .iter()
                .any(|line| line.contains("named and not measured rose")),
            "a site that says something and measures nothing is a rise in the named column, and refused",
        );
        check(
            moved(10, 10, 10, 71, 0)
                .iter()
                .any(|line| line.contains("unnamed rose")),
            "an unnamed site that arrived is refused",
        );
        check(
            moved(10, 10, 10, 63, 7).is_empty(),
            "seven sites classified as edges are allowed, and they leave the debt columns",
        );
        check(
            moved(10, 10, 10, 70, 0).is_empty(),
            "a tree that did not move is allowed",
        );
        let mut missing = BTreeMap::new();
        missing.insert("crates/sigha-text".to_string(), base);
        check(
            moved(10, 10, 10, 70, 0).is_empty()
                && verdict(&matrix, &missing)
                    .iter()
                    .any(|line| line.contains("no row in")),
            "a crate the pin does not have a row for is refused",
        );
        check(
            verdict(&missing, &matrix)
                .iter()
                .any(|line| line.contains("no function in the surface any more")),
            "a pin row the tree no longer has is refused",
        );
    }
    let _ = std::fs::remove_dir_all(&root);
    let failed: Vec<&(bool, String)> = checks.iter().filter(|(ok, _)| !ok).collect();
    if failed.is_empty() {
        println!(
            "trust --self-test: {} checks, 0 failed; the five states, totality, the four \
             regressions, the edge table's kinds and reasons, and the pin's own rows refuse what \
             they should",
            checks.len()
        );
        return 0;
    }
    for (_, what) in failed {
        eprintln!("trust --self-test: FAILED: {what}");
    }
    eprintln!("trust --self-test: {} checks, {} failed", checks.len(), checks.len() - checks.iter().filter(|(ok, _)| *ok).count());
    1
}
