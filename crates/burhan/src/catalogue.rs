//! The library index: every theorem the tree registers, as the kernel holds it.
//!
//! A library you cannot search is not a library. Until this module existed, the
//! only way to find a theorem was to read the Rust that builds it: the seven
//! `derived()` lists were the registry, nothing put them in one place, nothing
//! printed a statement beside a name, and nothing noticed a module whose list no
//! report read. `zorder`'s six theorems were in that state on 13 December 2026:
//! proved, registered, and printed by no report.
//!
//! So the index is built, not written. [`build`] calls every module's
//! `derived()` and reads each theorem the way the kernel holds it: the statement
//! through `peano::show`, the occurrence count from `Thm::occurrences`, the hypotheses, and
//! the variables the statement leaves free. `cargo xtask catalogue` prints it,
//! and `cargo xtask catalogue --check` holds it to `gates/catalogue.tsv`.
//!
//! The module table below is the only hand-written thing here, and the check
//! does not read it: it scans `crates/burhan/src` for every module that defines
//! `derived()` and refuses one this table does not name. A module that registers
//! theorems therefore cannot fall out of the index because somebody forgot to
//! edit a list.

use crate::kernel::{Error, Thm};
use crate::peano::{free_vars, show};

/// One theorem, as the kernel holds it.
///
/// Nothing here is a copy of a claim somebody wrote down: `statement` is the
/// kernel's own printing of the conclusion of a theorem the kernel built, so a
/// row cannot say something the proof does not.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The module that registers it: the file the theorem belongs to.
    pub module: &'static str,
    /// The name it is registered under.
    pub name: &'static str,
    /// The statement, printed by `peano::show`.
    pub statement: String,
    /// The hypotheses it is proved under, printed the same way.
    pub under: Vec<String>,
    /// The variables the statement leaves free: a scheme, not a closed theorem.
    pub free: Vec<String>,
    /// Rule applications, counted once per use: a premise used twice counts twice.
    ///
    /// This is `Thm::occurrences` and not `Thm::steps`: the two disagree for a proof
    /// that shares a sub-proof, and the pin's totals are this one.
    pub occurrences: usize,
    /// The rule applications behind it, by rule name, counted once per use.
    pub rules: Vec<(String, usize)>,
    /// Whether the derivation behind it can be emitted.
    pub derivation: String,
    /// Whether the recorded derivation is complete: every rule application in
    /// it has a record of what it was applied to. A theorem whose derivation
    /// is not complete is measured through part of itself, and this is the
    /// field that says so instead of leaving it to be inferred from a count.
    pub trace_complete: bool,
    /// Whether a search closed part of this derivation: `prove` answered a goal
    /// the tree did not write a proof for, and this theorem is built on that
    /// answer. A prover-backed theorem is still a theorem - the kernel checked
    /// every step - but it is not a proof somebody wrote, and the index says
    /// which is which instead of leaving the two in one pile.
    pub prover_backed: bool,
}

impl Entry {
    /// The assumption count: the hypotheses the theorem is proved under.
    pub fn assumptions(&self) -> usize {
        self.under.len()
    }
}

/// The list one module keeps: its theorems, by name, built through the kernel.
pub type List = fn() -> Result<Vec<(&'static str, Thm)>, Error>;

/// The modules that register theorems, and the list each one keeps.
///
/// Ordered by module, and within a module by the order of its `derived()` list,
/// so the index has one order that is the tree's rather than a second one
/// somebody chose here.
pub const MODULES: [(&str, &str, List); 27] = [
    ("affine", crate::affine::LABEL, crate::affine::derived),
    ("c3", crate::c3::LABEL, crate::c3::derived),
    ("data", crate::data::LABEL, crate::data::derived),
    ("divmod", crate::divmod::LABEL, crate::divmod::derived),
    ("dual", crate::dual::LABEL, crate::dual::derived),
    ("eisenstein", crate::eisenstein::LABEL, crate::eisenstein::derived),
    ("eisenstein_nt", crate::eisenstein_nt::LABEL, crate::eisenstein_nt::derived),
    ("fraction", crate::fraction::LABEL, crate::fraction::derived),
    ("grassmann", crate::grassmann::LABEL, crate::grassmann::derived),
    ("gauss", crate::gauss::LABEL, crate::gauss::derived),
    ("kraft", crate::kraft::LABEL, crate::kraft::derived),
    ("lattice", crate::lattice::LABEL, crate::lattice::derived),
    ("machine", crate::machine::LABEL, crate::machine::derived),
    ("metric", crate::metric::LABEL, crate::metric::derived),
    ("order", crate::order::LABEL, crate::order::derived),
    ("parity", crate::parity::LABEL, crate::parity::derived),
    ("peano", crate::peano::LABEL, crate::peano::derived),
    ("perm", crate::perm::LABEL, crate::perm::derived),
    ("pow", crate::pow::LABEL, crate::pow::derived),
    ("subtract", crate::subtract::LABEL, crate::subtract::derived),
    ("tensor", crate::tensor::LABEL, crate::tensor::derived),
    ("total", crate::total::LABEL, crate::total::derived),
    ("triangle", crate::triangle::LABEL, crate::triangle::derived),
    ("trig", crate::trig::LABEL, crate::trig::derived),
    ("tropical", crate::tropical::LABEL, crate::tropical::derived),
    ("z", crate::z::LABEL, crate::z::derived),
    ("zorder", crate::zorder::LABEL, crate::zorder::derived),
];

/// Every registered theorem, rebuilt through the kernel.
///
/// The build is the tree's own code, so this cannot report a theorem the tree
/// does not have, and a proof that stops building stops the index rather than
/// leaving a row behind.
pub fn build() -> Result<Vec<Entry>, Error> {
    let mut out = Vec::new();
    for (module, _, _) in MODULES {
        out.extend(build_module(module)?);
    }
    Ok(out)
}

/// One module's theorems, rebuilt through the kernel, and nothing else.
///
/// The whole index in one process is the natural shape and it has a ceiling: a
/// rule application keeps the terms it was applied to, so a proof of a million
/// steps is on the order of a gigabyte of rendered strings, and a caller that
/// wants every module at once holds all of them together. A caller that wants one
/// module at a time asks for one, and `cargo xtask catalogue` does exactly that -
/// a process a module, so the ceiling is the largest single module and not the
/// sum of them.
pub fn build_module(module: &str) -> Result<Vec<Entry>, Error> {
    let Some((name, _, list)) = MODULES.iter().find(|(m, _, _)| *m == module) else {
        return Err(Error::Shape("catalogue: no module of that name"));
    };
    let mut out = Vec::new();
    for (theorem, thm) in list()? {
        out.push(Entry {
            module: name,
            name: theorem,
            statement: show(thm.concl()),
            under: thm.hyps().iter().map(show).collect(),
            free: free_vars(thm.concl()),
            occurrences: thm.occurrences(),
            rules: thm.rule_uses().into_iter().map(|(r, n)| (r.to_string(), n)).collect(),
            derivation: thm.derivation_state().to_string(),
            trace_complete: thm.trace_complete().is_ok(),
            prover_backed: thm.prover_backed(),
        });
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The index builds, and every row is a theorem with a statement and at
    /// least one kernel step: a row with no statement would be a name with
    /// nothing behind it, which is the shape this module exists to refuse.
    /// Four theorems whose derivations are complete and whose two counters
    /// disagree, because one lemma is used more than once: `steps()` counts the
    /// records in the derivation and `occurrences` counts the uses. Sharing is
    /// not a fault, and a counter that looks for incomplete derivations has to
    /// let these four through - so they are named here, and the day one of
    /// them stops sharing or stops being complete, this test says so.
    #[test]
    fn sharing_is_not_an_incomplete_derivation() {
        let wanted = [
            ("peano", "mul_cancel"),
            ("peano", "mul_distinct"),
            ("peano", "mul_injective"),
            ("total", "le_total"),
        ];
        for (module, want) in wanted {
            let list = MODULES
                .iter()
                .find(|(m, _, _)| *m == module)
                .map(|(_, _, l)| l())
                .expect("the module registers theorems")
                .expect("its theorems build");
            let (name, thm) = list
                .iter()
                .find(|(n, _)| *n == want)
                .unwrap_or_else(|| panic!("{module}::{want} is gone"));
            assert!(
                thm.steps() < thm.occurrences(),
                "{module}::{name} no longer shares a premise: {} records, {} uses",
                thm.steps(),
                thm.occurrences()
            );
            assert!(
                thm.trace_complete().is_ok(),
                "{module}::{name} shares a premise and its derivation is incomplete"
            );
        }
    }

    #[test]
    fn every_registered_theorem_arrives_with_a_statement() {
        let entries = build().expect("the index builds");
        assert!(!entries.is_empty(), "the index is empty");
        for e in &entries {
            assert!(!e.statement.is_empty(), "{} has no statement", e.name);
            assert!(e.occurrences > 0, "{} reports no rule applications", e.name);
            assert!(
                e.assumptions() == e.under.len(),
                "{} counts its hypotheses two ways",
                e.name
            );
        }
    }

    /// A name is registered once. Two modules registering one name would make
    /// the index ambiguous: a search would return one theorem and hide the
    /// other.
    #[test]
    fn no_name_is_registered_twice() {
        let entries = build().expect("the index builds");
        let mut seen = std::collections::BTreeSet::new();
        for e in &entries {
            assert!(seen.insert(e.name), "{} is registered twice", e.name);
        }
    }

    /// Every module in the table is a module that exists and returns a list: the
    /// check compares this table against the tree from outside, and this is the
    /// half that can be answered from inside.
    ///
    /// Nothing here is a number written by hand. A count typed into the test is a
    /// number two lanes have to edit in the same commit, and two lanes editing one
    /// number in different commits is a conflict in a file that has nothing to do
    /// with either of them. What the count was protecting is the agreement between
    /// this table and the pin: every module in the table builds, and every module
    /// in the table has a row in the pin. Both are read off the tree, so a lane
    /// that adds a module adds its row and this test asks nothing of the next lane.
    #[test]
    fn the_table_names_every_module_and_each_one_builds() {
        for (module, _, list) in MODULES {
            let v = list().expect("a module's list builds");
            assert!(!v.is_empty(), "{module} registers nothing");
        }

        // The pin writes one row per module and a last row named `all` that totals
        // them; the total is not a module, so it is not one of the rows compared.
        const PIN: &str = include_str!("../../../gates/catalogue.tsv");
        let rows: std::collections::BTreeSet<&str> = PIN
            .lines()
            .filter(|line| !line.starts_with('#') && !line.trim().is_empty())
            .filter_map(|line| line.split('\t').next())
            .filter(|module| *module != "all")
            .collect();
        assert_eq!(
            rows.len(),
            MODULES.len(),
            "gates/catalogue.tsv pins {} module(s) and the table registers {}",
            rows.len(),
            MODULES.len()
        );
        for (module, _, _) in MODULES {
            assert!(
                rows.contains(module),
                "{module} registers theorems and has no row in gates/catalogue.tsv"
            );
        }
    }

    /// A module owns the heading `peano::report` prints it under, so the report
    /// cannot have a module it does not print. The compiler is the first half of
    /// that: `MODULES` carries a label per entry, and an entry without one does
    /// not build. This is the second half: a label that is blank or that another
    /// module already uses prints two blocks a reader cannot tell apart.
    #[test]
    fn every_module_prints_under_a_heading_of_its_own() {
        let mut seen = std::collections::BTreeMap::new();
        for (module, label, _) in MODULES {
            assert!(!label.trim().is_empty(), "{module} prints under no heading");
            if let Some(other) = seen.insert(label, module) {
                assert!(false, "{module} and {other} print under `{label}`");
            }
        }
    }
}


#[cfg(test)]
mod printed_form_tests {
    use super::*;
    use crate::kernel::{Expr, Prop};

    /// A term as the printer writes it, back as a term.
    ///
    /// `show_term` parenthesises every compound term, so the operators the
    /// division sentence prints between the five terms are unambiguous.
    fn term(s: &str) -> Option<(Expr, &str)> {
        let s = s.trim_start();
        if let Some(rest) = s.strip_prefix('(') {
            let (a, rest) = term(rest)?;
            let rest = rest.trim_start();
            if let Some(rest) = rest.strip_prefix("+ ") {
                let (b, rest) = term(rest)?;
                return Some((Expr::Add(Box::new(a), Box::new(b)), rest.trim_start().strip_prefix(')')?));
            }
            let rest = rest.strip_prefix("* ")?;
            let (b, rest) = term(rest)?;
            return Some((Expr::Mul(Box::new(a), Box::new(b)), rest.trim_start().strip_prefix(')')?));
        }
        if let Some(rest) = s.strip_prefix("S(") {
            let (a, rest) = term(rest)?;
            return Some((Expr::Succ(Box::new(a)), rest.trim_start().strip_prefix(')')?));
        }
        if s.starts_with(|c: char| c.is_ascii_digit()) {
            let end = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
            return Some((Expr::Lit(s[..end].parse().ok()?), &s[end..]));
        }
        let end = s
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == ':'))
            .unwrap_or(s.len());
        if end == 0 {
            return None;
        }
        let name = &s[..end];
        let rest = s[end..].trim_start();
        let Some(rest) = rest.strip_prefix('(') else {
            return Some((Expr::Var(name.to_string()), rest));
        };
        let mut args = Vec::new();
        let mut rest = rest.trim_start();
        if let Some(r) = rest.strip_prefix(')') {
            return Some((Expr::App(name.to_string(), args), r));
        }
        loop {
            let (a, r) = term(rest)?;
            args.push(a);
            let r = r.trim_start();
            if let Some(r) = r.strip_prefix(',') {
                rest = r.trim_start();
                continue;
            }
            return Some((Expr::App(name.to_string(), args), r.strip_prefix(')')?));
        }
    }

    /// A term with the three call heads read by the name they print: `App`,
    /// `Sym` and `Apply` all print as `head(args)`.
    #[derive(PartialEq, Eq, Debug)]
    enum T {
        Var(String),
        Lit(u128),
        Succ(Box<T>),
        Add(Box<T>, Box<T>),
        Mul(Box<T>, Box<T>),
        Call(String, Vec<T>),
    }

    fn canon(e: &Expr) -> T {
        match e {
            Expr::Var(v) => T::Var(v.clone()),
            Expr::Lit(n) => T::Lit(*n),
            Expr::Succ(a) => T::Succ(Box::new(canon(a))),
            Expr::Add(a, b) => T::Add(Box::new(canon(a)), Box::new(canon(b))),
            Expr::Mul(a, b) => T::Mul(Box::new(canon(a)), Box::new(canon(b))),
            Expr::App(f, xs) | Expr::Sym(f, xs) => {
                T::Call(f.clone(), xs.iter().map(canon).collect())
            }
            Expr::Apply(h, xs) => {
                let head = match &**h {
                    Expr::Var(v) => v.clone(),
                    other => crate::peano::show_term(other),
                };
                T::Call(head, xs.iter().map(canon).collect())
            }
        }
    }

    /// The five terms of a printed division, read back out of the sentence.
    fn division(text: &str) -> Option<(Expr, Expr, Expr, Expr, Expr)> {
        let (a, r) = term(text)?;
        let r = r.trim_start().strip_prefix('=')?.trim_start();
        let (q, r) = term(r)?;
        let r = r.trim_start().strip_prefix('*')?.trim_start();
        let (k, r) = term(r)?;
        let r = r.trim_start().strip_prefix('+')?.trim_start();
        let (rem, r) = term(r)?;
        let r = r.trim_start().strip_prefix("and S(")?;
        let (rem2, r) = term(r)?;
        let r = r.trim_start().strip_prefix(')')?.trim_start();
        let r = r.strip_prefix('+')?.trim_start();
        let (w, r) = term(r)?;
        let r = r.trim_start().strip_prefix('=')?.trim_start();
        let (k2, r) = term(r)?;
        if !r.trim().is_empty() {
            return None;
        }
        // The two remainders the sentence names are the same term, and the two
        // divisors are the same term: a sentence that says `r` in one place and
        // `S(r)` in the other is the shape this test exists to refuse.
        if canon(&rem) != canon(&rem2) || canon(&k) != canon(&k2) {
            return None;
        }
        Some((a, k, q, rem, w))
    }

    fn divisions(p: &Prop, out: &mut Vec<Prop>) {
        if crate::divmod::unpack(p).is_some() {
            out.push(p.clone());
        }
        match p {
            Prop::Eq(a, b) => {
                let _ = (a, b);
            }
            Prop::Le(..) | Prop::Pow(..) | Prop::ZEq(..) | Prop::False => {}
            Prop::Imp(a, b) | Prop::Or(a, b) | Prop::And(a, b) => {
                divisions(a, out);
                divisions(b, out);
            }
            Prop::All(_, b) | Prop::AllOf(_, _, b) | Prop::Exists(_, b) => divisions(b, out),
        }
    }

    /// Every division the index prints is the term the kernel holds.
    ///
    /// `show` printed the second equation of `DivMod` as `r + w = k` where the
    /// kernel's term is `S(r) + w = k`, so 21 rows printed an equation that is
    /// false as written: `divmod_identity` read `0 + 0 = S(0)` and the term is
    /// `S(0) + 0 = S(0)`. This test reads the printed sentence back and rebuilds
    /// the proposition from it, so the two cannot drift again: a printer that
    /// rounds a term off fails here, and it failed on the tree before the fix.
    #[test]
    fn every_printed_division_is_the_kernel_term() {
        let mut rows = 0;
        let mut nodes = 0;
        for (module, _, list) in MODULES {
            let entries = list().unwrap_or_else(|e| panic!("{module} does not build: {e:?}"));
            for (name, thm) in &entries {
                let mut found = Vec::new();
                divisions(thm.concl(), &mut found);
                if found.is_empty() {
                    continue;
                }
                rows += 1;
                for node in &found {
                    nodes += 1;
                    let text = show(node);
                    let Some((a, k, q, r, w)) = division(&text) else {
                        panic!("{module}::{name}: `{text}` does not read back as a division");
                    };
                    assert_eq!(
                        crate::divmod::divmod(&a, &k, &q, &r, &w),
                        *node,
                        "{module}::{name}: `{text}` is not the term the kernel holds"
                    );
                }
            }
        }
        // The page lists 21 rows; a row that leaves the shape is a change to a
        // statement and the pin's fingerprint says so, so this is a floor.
        assert!(rows >= 21, "the division rows were read: {rows}");
        assert!(nodes >= rows, "every row carries its node: {nodes} in {rows} rows");
    }
}

#[cfg(test)]
mod artifact_fingerprints {
    use super::*;

    fn fnv(bytes: &[u8]) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        for b in bytes {
            h ^= *b as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    }

    /// One line per emittable theorem: `module/name<TAB>bytes<TAB>fnv`.
    ///
    /// This is how a change to the recorder's record is held to the tree it was made
    /// on: run it before the change and after it, and the two files must be the same
    /// file. `BURHAN_MODULE` runs one module, because all 23 in one process is the
    /// memory the xtask splits across processes for the same reason.
    #[test]
    fn print_every_artifact() {
        let only = std::env::var("BURHAN_MODULE").ok();
        for (module, _, list) in MODULES {
            if let Some(want) = &only {
                if want != module {
                    continue;
                }
            }
            let Ok(theorems) = list() else { continue };
            for (name, thm) in theorems {
                if thm.derivation_state() != "emittable" {
                    continue;
                }
                match crate::recorder::emit(&thm) {
                    Ok(text) => println!(
                        "{module}/{name}\t{}\t{:016x}",
                        text.len(),
                        fnv(text.as_bytes())
                    ),
                    Err(e) => println!("{module}/{name}\tERR\t{e:?}"),
                }
            }
        }
    }
}

#[cfg(test)]
mod scratch_identity {
    use super::*;
    use crate::kernel::{self, Expr, Prop};

    fn strip(p: &Prop) -> (usize, &Prop) {
        let mut wraps = 0;
        let mut body = p;
        loop {
            match body {
                Prop::All(_, inner) => {
                    wraps += 1;
                    body = inner;
                }
                Prop::Imp(_, inner) => {
                    wraps += 1;
                    body = inner;
                }
                _ => break,
            }
        }
        (wraps, body)
    }

    fn kinds(e: &Expr, out: &mut Vec<&'static str>) {
        match e {
            Expr::Var(_) | Expr::Lit(_) => {}
            Expr::Succ(a) => {
                out.push("Succ");
                kinds(a, out);
            }
            Expr::Add(a, b) | Expr::Mul(a, b) => {
                kinds(a, out);
                kinds(b, out);
            }
            Expr::App(_, args) => {
                out.push("App");
                for a in args {
                    kinds(a, out);
                }
            }
            Expr::Sym(_, args) => {
                out.push("Sym");
                for a in args {
                    kinds(a, out);
                }
            }
            Expr::Apply(h, args) => {
                out.push("Apply");
                kinds(h, out);
                for a in args {
                    kinds(a, out);
                }
            }
        }
    }

    #[test]
    fn measure_identity_path() {
        let mut total = 0usize;
        let mut equations = 0usize;
        let mut closed = 0usize;
        let mut closed_steps = 0usize;
        let mut closed_eq = 0usize;
        let mut closed_zeq = 0usize;
        let mut outside: Vec<(String, String)> = Vec::new();
        let mut other: Vec<String> = Vec::new();
        let mut failed_lists: Vec<String> = Vec::new();
        for (module, _, list) in MODULES {
            let rows = match list() {
                Ok(rows) => rows,
                Err(e) => {
                    failed_lists.push(format!("{module}: {e:?}"));
                    continue;
                }
            };
            for (name, thm) in rows {
                total += 1;
                let (wraps, body) = strip(thm.concl());
                match body {
                    Prop::Eq(..) | Prop::ZEq(..) => {
                        equations += 1;
                        if kernel::identity(body).is_ok() {
                            closed += 1;
                            closed_steps += 1 + wraps + thm.hyps().len();
                            match body {
                                Prop::Eq(..) => closed_eq += 1,
                                _ => closed_zeq += 1,
                            }
                        } else {
                            let mut found = Vec::new();
                            match body {
                                Prop::Eq(a, b) => {
                                    kinds(a, &mut found);
                                    kinds(b, &mut found);
                                }
                                Prop::ZEq(a, b, c, d) => {
                                    kinds(a, &mut found);
                                    kinds(b, &mut found);
                                    kinds(c, &mut found);
                                    kinds(d, &mut found);
                                }
                                _ => {}
                            }
                            found.sort();
                            found.dedup();
                            outside.push((
                                format!(
                                    "{module}::{name} :: {} :: hyps={}",
                                    found.join("+"),
                                    thm.hyps().len()
                                ),
                                crate::peano::show(thm.concl()),
                            ));
                        }
                    }
                    _ => other.push(format!("{module}::{name}")),
                }
            }
        }
        println!(
            "IDENTITY total={total} equations={equations} closed={closed} (eq={closed_eq} zeq={closed_zeq}) steps={closed_steps} outside={} other={}",
            outside.len(),
            other.len()
        );
        for (name, statement) in outside.iter() {
            println!("OUTSIDE {name} :: {statement}");
        }
        for name in other.iter().take(8) {
            println!("NOTEQ {name}");
        }
        for row in &failed_lists {
            println!("LISTFAIL {row}");
        }
    }
}
