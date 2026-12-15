//! `cargo xtask library --check|--write`: the burhan library page.
//!
//! `docs/burhan-library.md` is not written by hand. It is the template
//! `crates/burhan/docs/library-template.md` with every number filled in from the tree: the
//! rows come from `burhan::library::rows()`, which rebuilds each registered theorem through
//! the kernel, and the reference tables are checked against the tree in both directions -
//! every name the table lists is in the tree, and every name the tree has is in the table.
//!
//! `--check` renders the page and compares it byte for byte with the file; a difference is a
//! failure and prints the first lines that differ. `--write` writes it. `--write` is never
//! run in CI: a workflow that regenerated the page would hide the change instead of failing
//! on it.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use burhan::catalogue::MODULES;
use burhan::library::Row;

/// The documents this renderer owns: the template it is rendered from, and the file it writes.
///
/// Both are rendered from the same rows, so a theorem that moves moves both or neither, and
/// `--check` holds both to the tree. A document written by hand next to a document rendered
/// from the tree is a document that goes stale without a gate noticing.
const DOCS: [(&str, &str); 2] = [
    ("crates/burhan/docs/library-template.md", "docs/burhan-library.md"),
    ("crates/burhan/docs/one-relation-template.md", "docs/one-relation.md"),
];

/// The domains the index is grouped into, in page order, with the modules each owns.
///
/// A module that registers theorems and is not in one of these lists fails the check: the
/// index would otherwise drop it silently, which is the defect `catalogue::MODULES` exists to
/// stop one level down.
const DOMAINS: [&[&str]; 10] = [
    &["peano", "pow", "perm", "total"],
    &["order", "subtract", "tropical"],
    &["divmod"],
    &["parity"],
    &["z", "zorder"],
    &["fraction"],
    &["eisenstein", "eisenstein_nt", "lattice", "metric", "trig"],
    &["affine", "dual", "grassmann"],
    &["kraft", "c3", "machine"],
    &["data"],
];

/// The defining relations in the tree, and the modules that carry each one.
///
/// "One relation" is a claim the tree does not support, so the table is data and the count is
/// the tree's: a module that gains theorems moves its relation's total, and a module that is in
/// none of these lists fails the check rather than dropping out of the table.
const RELATIONS: [(&str, &str, &[&str]); 4] = [
    (
        "`w^2 + w + 1 = 0`, the Eisenstein relation",
        "`eisenstein`, `eisenstein_nt`, `metric`, `trig`",
        &["eisenstein", "eisenstein_nt", "metric", "trig"],
    ),
    (
        "the integer pair `(a, b) ~ (c, d)` when `a + d = c + b`",
        "`z`, `zorder`",
        &["z", "zorder"],
    ),
    ("`e^2 = 0`, the dual numbers on one generator", "`dual`", &["dual"]),
    (
        "`x_i x_j = -x_j x_i` and `x_i^2 = 0`, the exterior algebra",
        "`grassmann`",
        &["grassmann"],
    ),
];

/// The registered pieces the live route stands on, in the order the page lists them.
const PIECES: [&str; 10] = [
    "region_same",
    "region_mixed",
    "region_sharp",
    "selection",
    "distance_le_of_region",
    "four_sum_form",
    "four_sum_square",
    "sharp_bound_attained",
    "squares_zero",
    "zero_or_succ",
];

/// The division theorems the page prints with both counters.
const DIVMOD_COUNTERS: [&str; 6] = [
    "divmod_identity",
    "divmod_total",
    "divmod_unique",
    "euclidean_division",
    "nearest_division",
    "divmod_bounds",
];

/// The three statements the multiplicativity work would need, with their counters.
const BRIDGE: [&str; 3] = ["two_u_is_x", "four_v_is_k_plus_x", "k_is_four_v_minus_two_u"];

/// Everything the renderer reads from the tree, once.
struct Ctx {
    rows: Vec<Row>,
    at: BTreeMap<String, usize>,
    /// `gates/matrix/unclaimed.tsv`: theorem -> the class the matrix gives it.
    unclaimed: BTreeMap<String, String>,
    /// `gates/catalogue.tsv`: module -> (theorems, occurrences, assumptions).
    pin: BTreeMap<String, (usize, usize, usize)>,
    pin_all: Option<(usize, usize, usize)>,
}

impl Ctx {
    fn row(&self, name: &str) -> Result<&Row, String> {
        match self.at.get(name) {
            Some(i) => Ok(&self.rows[*i]),
            None => Err(format!("the page names `{name}` and the tree does not register it")),
        }
    }

    fn modules(&self) -> Vec<String> {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        for r in self.rows.iter() {
            seen.insert(r.module.clone());
        }
        seen.into_iter().collect()
    }

    fn tot_occ(&self) -> usize { self.rows.iter().map(|r| r.occ).sum() }
    fn tot_steps(&self) -> usize { self.rows.iter().map(|r| r.steps).sum() }
    fn tot_hyps(&self) -> usize { self.rows.iter().map(|r| r.hyps).sum() }
    fn edges(&self) -> usize { self.rows.iter().map(|r| r.deps.len()).sum() }

    fn count_state(&self, state: &str) -> usize {
        self.rows.iter().filter(|r| r.deriv == state).count()
    }

    fn steps_of(&self, state: &str) -> usize {
        self.rows.iter().filter(|r| r.deriv == state).map(|r| r.steps).sum()
    }

    fn occ_of(&self, state: &str) -> usize {
        self.rows.iter().filter(|r| r.deriv == state).map(|r| r.occ).sum()
    }

    /// The theorems no function in the tree calls, by name.
    fn unused(&self) -> Vec<&Row> {
        let mut v: Vec<&Row> = self.rows.iter().filter(|r| r.callers.is_empty()).collect();
        v.sort_by(|a, b| a.name.cmp(&b.name));
        v
    }

    /// Of those, the ones the matrix classes `instance`, `structural` or `rule`: orphans, not
    /// claims.
    fn helpers(&self) -> Vec<&Row> {
        self.unused()
            .into_iter()
            .filter(|r| matches!(self.unclaimed.get(&r.name).map(|s| s.as_str()), Some("instance") | Some("structural") | Some("rule")))
            .collect()
    }

    /// The rest: claims nobody builds on.
    fn claims(&self) -> Vec<&Row> {
        self.unused()
            .into_iter()
            .filter(|r| !matches!(self.unclaimed.get(&r.name).map(|s| s.as_str()), Some("instance") | Some("structural") | Some("rule")))
            .collect()
    }
}

/// `1856749` as `1,856,749`.
fn comma(n: usize) -> String {
    let s = n.to_string();
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i > 0 && (s.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// One table cell: `code`, with a pipe escaped, or `-` for nothing.
fn cell(s: &str) -> String {
    if s.is_empty() {
        "-".to_string()
    } else {
        format!("`{}`", s.replace('|', "\\|"))
    }
}

fn list_cell(v: &[String]) -> String {
    if v.is_empty() {
        "-".to_string()
    } else {
        v.iter().map(|d| format!("`{d}`")).collect::<Vec<_>>().join(", ")
    }
}

/// A markdown table: the header, the separator, then a row a line.
fn table(header: &[&str], body: &[Vec<String>]) -> String {
    let mut out = String::new();
    out.push_str(&format!("| {} |\n", header.join(" | ")));
    out.push_str(&format!("| {} |\n", vec!["---"; header.len()].join(" | ")));
    for row in body.iter() {
        out.push_str(&format!("| {} |\n", row.join(" | ")));
    }
    out.pop();
    out
}

fn row_of(cells: &[&str]) -> Vec<String> {
    cells.iter().map(|c| c.to_string()).collect()
}

// ---------------------------------------------------------------- the tables the page needs

/// The table for a placeholder, or `None` when that table is written into the template.
fn table_for(ctx: &Ctx, n: usize) -> Result<Option<String>, String> {
    let t = match n {
        1 => totals(ctx),
        2 => split(ctx),
        5 => module_benchmark(ctx)?,
        7..=16 => index_table(ctx, DOMAINS[n - 7]),
        17 => holes(ctx),
        19 => pieces(ctx)?,
        20 => most_used(ctx),
        21 => classed(ctx, ctx.helpers(), "-"),
        22 => classed(ctx, ctx.claims(), "has a cell"),
        27 => divmod_counters(ctx)?,
        29 => bridge(ctx)?,
        25 => environments()?,
        33 => lowest(ctx),
        34 => applied(ctx),
        35 => division_rows(ctx),
        _ => return Ok(None),
    };
    Ok(Some(t))
}

/// The declared types, their constructors, and the folds over them: printed from the
/// environments the tree builds, so a type added to an environment lands on the page.
fn environments() -> Result<String, String> {
    let mut body: Vec<Vec<String>> = Vec::new();
    for (label, env) in [
        ("c3::c3_environment()", burhan::c3::c3_environment()),
        ("c3::sign_environment()", burhan::c3::sign_environment()),
        ("kraft::kraft_environment()", burhan::kraft::kraft_environment()),
    ] {
        let env = env.map_err(|e| format!("`{label}` does not build: {e:?}"))?;
        let mut first = true;
        for sig in env.signatures() {
            let ctors: Vec<String> = sig.ctors.iter().map(|c| {
                if c.args.is_empty() {
                    format!("`{}`", c.name)
                } else {
                    let args: Vec<String> = c.args.iter().map(ty_name).collect();
                    format!("`{}({})`", c.name, args.join(", "))
                }
            }).collect();
            body.push(vec![
                if first { format!("`{label}`") } else { String::new() },
                format!("`{}`", sig.name),
                ctors.join(", "),
            ]);
            first = false;
        }
    }
    Ok(table(&["environment", "type", "constructors"], &body))
}

/// A constructor argument as the page prints it: `self` for the type being declared, `Nat`
/// for the kernel's naturals, and a declared type by name.
fn ty_name(t: &burhan::data::Ty) -> String {
    use burhan::data::Ty;
    match t {
        Ty::Nat => "Nat".to_string(),
        Ty::Param(p) => p.clone(),
        Ty::SelfType => "self".to_string(),
        Ty::Named(n, args) => {
            if args.is_empty() {
                n.clone()
            } else {
                format!("{}({})", n, args.iter().map(ty_name).collect::<Vec<_>>().join(", "))
            }
        }
        Ty::Arrow(a, b) => format!("{} -> {}", ty_name(a), ty_name(b)),
    }
}

fn class_or(ctx: &Ctx, name: &str, missing: &str) -> String {
    ctx.unclaimed.get(name).cloned().unwrap_or_else(|| missing.to_string())
}

fn totals(ctx: &Ctx) -> String {
    let measured = ctx.steps_of("emittable") + ctx.steps_of("hole");
    let tree = ctx.steps_of("no-derivation");
    table(
        &["number", "value", "counter"],
        &[
            row_of(&["theorems", &ctx.rows.len().to_string(), "rows of `derived()`, rebuilt by the kernel"]),
            row_of(&["modules", &ctx.modules().len().to_string(), "`catalogue::MODULES`"]),
            row_of(&["rule applications (uses)", &comma(ctx.tot_occ()), "`Thm::occurrences`, summed"]),
            row_of(&[
                "rule applications (records)",
                &format!("{} = {} measured + {} tree size", comma(ctx.tot_steps()), comma(measured), comma(tree)),
                "`Thm::steps`, summed - the split is the next table",
            ]),
            row_of(&["assumptions", &ctx.tot_hyps().to_string(), "`Thm::hyps`, summed"]),
            row_of(&["emittable derivations", &ctx.count_state("emittable").to_string(), "`Thm::derivation_state`"]),
            row_of(&["derivations with a hole", &ctx.count_state("hole").to_string(), "`Thm::derivation_state`"]),
            row_of(&["no derivation to emit", &ctx.count_state("no-derivation").to_string(), "`Thm::derivation_state`"]),
            row_of(&["prover-backed", &ctx.rows.iter().filter(|r| r.prover_backed).count().to_string(), "`Thm::prover_backed`"]),
            row_of(&["dependencies (edges)", &ctx.edges().to_string(), "`depends on`, below"]),
        ],
    )
}

fn split(ctx: &Ctx) -> String {
    let tr = ctx.count_state("emittable") + ctx.count_state("hole");
    let em = ctx.count_state("emittable");
    let ho = ctx.count_state("hole");
    let nd = ctx.count_state("no-derivation");
    let tr_steps = comma(ctx.steps_of("emittable") + ctx.steps_of("hole"));
    let nd_steps = comma(ctx.steps_of("no-derivation"));
    let tr_occ = comma(ctx.occ_of("emittable") + ctx.occ_of("hole"));
    let nd_occ = comma(ctx.occ_of("no-derivation"));
    table(
        &["set", "theorems", "what `Thm::steps` returns", "what that number is", "`Thm::occurrences`"],
        &[
            row_of(&["with a recorded derivation", &tr.to_string(), &tr_steps, "distinct rule applications, measured", &tr_occ]),
            row_of(&["... of which emittable", &em.to_string(), &comma(ctx.steps_of("emittable")), "measured", &comma(ctx.occ_of("emittable"))]),
            row_of(&["... of which a derivation with a hole", &ho.to_string(), &comma(ctx.steps_of("hole")), "measured", &comma(ctx.occ_of("hole"))]),
            row_of(&[
                "no derivation to record",
                &nd.to_string(),
                &nd_steps,
                "**tree size, not a cost**: `occurrences` returned instead",
                &nd_occ,
            ]),
            row_of(&[
                "**all**",
                &format!("**{}**", ctx.rows.len()),
                &format!("**{}** = {} + {}", comma(ctx.tot_steps()), tr_steps, nd_steps),
                &format!("{tr_steps} measured, {nd_steps} tree size"),
                &format!("**{}** = {} + {}", comma(ctx.tot_occ()), tr_occ, nd_occ),
            ]),
        ],
    )
}

fn module_benchmark(ctx: &Ctx) -> Result<String, String> {
    let mut body: Vec<Vec<String>> = Vec::new();
    let mut disagree: Vec<String> = Vec::new();
    for m in ctx.modules() {
        let mine: Vec<&Row> = ctx.rows.iter().filter(|r| r.module == m).collect();
        let q = (mine.len(), mine.iter().map(|r| r.occ).sum::<usize>(), mine.iter().map(|r| r.hyps).sum::<usize>());
        let pin = ctx.pin.get(&m);
        let verdict = match pin {
            Some(p) if *p == q => "agrees".to_string(),
            Some(p) => {
                disagree.push(m.clone());
                format!("**differs: pin says {:?}**", p)
            }
            None => {
                disagree.push(m.clone());
                "**differs: no pin row**".to_string()
            }
        };
        body.push(row_of(&[&format!("`{m}`"), &q.0.to_string(), &comma(q.1), &q.2.to_string(), &verdict]));
    }
    let all = (ctx.rows.len(), ctx.tot_occ(), ctx.tot_hyps());
    let all_verdict = match ctx.pin_all {
        Some(p) if p == all => "agrees with the pin's `all` row".to_string(),
        Some(p) => format!("**differs: pin says {:?}**", p),
        None => "**differs: no `all` row**".to_string(),
    };
    body.push(row_of(&[
        "**all**",
        &format!("**{}**", all.0),
        &format!("**{}**", comma(all.1)),
        &format!("**{}**", all.2),
        &all_verdict,
    ]));
    if !disagree.is_empty() {
        return Err(format!(
            "`gates/catalogue.tsv` and the tree disagree on {}: {} - run `cargo xtask catalogue --write` or fix the proofs",
            disagree.len(),
            disagree.join(", ")
        ));
    }
    Ok(table(&["module", "theorems", "occurrences", "assumptions", "pin"], &body))
}

fn index_table(ctx: &Ctx, mods: &[&str]) -> String {
    let mut body: Vec<Vec<String>> = Vec::new();
    for m in mods.iter() {
        for r in ctx.rows.iter().filter(|r| &r.module == m) {
            let mut mark = String::new();
            if r.prover_backed { mark.push_str(" †"); }
            if r.divmod { mark.push_str(" ‡"); }
            body.push(row_of(&[
                &format!("`{}`{mark}", r.name),
                &cell(&r.stmt),
                &cell(&r.under),
                &comma(r.steps),
                &comma(r.occ),
                &r.deriv,
                &list_cell(&r.deps),
                &list_cell(&r.used),
                &format!("`{}`", r.place),
            ]));
        }
    }
    table(&["theorem", "statement", "under", "steps", "occ", "state", "depends on", "used by", "where"], &body)
}

fn holes(ctx: &Ctx) -> String {
    let mut v: Vec<&Row> = ctx.rows.iter().filter(|r| r.deriv == "hole").collect();
    v.sort_by(|a, b| (a.name != "pow_add_all").cmp(&(b.name != "pow_add_all")).then(a.place.cmp(&b.place)));
    let mut body: Vec<Vec<String>> = Vec::new();
    for r in v {
        let what = if r.hyps > 0 {
            "the step the derivation stops at, carried as a hypothesis"
        } else {
            "none: the row carries no hypothesis and still has no derivation"
        };
        body.push(row_of(&[&format!("`{}`", r.name), &format!("`{}`", r.place), &r.hyps.to_string(), &comma(r.occ), what]));
    }
    table(&["theorem", "place", "hypotheses", "`Thm::occurrences`", "what the assumption is"], &body)
}

fn pieces(ctx: &Ctx) -> Result<String, String> {
    let mut body: Vec<Vec<String>> = Vec::new();
    for n in PIECES {
        let r = ctx.row(n)?;
        body.push(row_of(&[&format!("`{n}`"), &format!("`{}`", r.place), &comma(r.occ), &r.deriv]));
    }
    Ok(table(&["piece", "place", "`Thm::occurrences`", "state"], &body))
}

fn most_used(ctx: &Ctx) -> String {
    let mut v: Vec<&Row> = ctx.rows.iter().collect();
    v.sort_by(|a, b| b.used.len().cmp(&a.used.len()).then(a.name.cmp(&b.name)));
    let body: Vec<Vec<String>> = v
        .iter()
        .take(12)
        .map(|r| row_of(&[&format!("`{}`", r.name), &r.used.len().to_string(), &comma(r.steps), &format!("`{}`", r.module)]))
        .collect();
    table(&["theorem", "used by", "steps", "module"], &body)
}

fn classed(ctx: &Ctx, v: Vec<&Row>, missing: &str) -> String {
    let body: Vec<Vec<String>> = v
        .iter()
        .map(|r| {
            row_of(&[
                &format!("`{}`", r.name),
                &cell(&r.stmt),
                &comma(r.steps),
                &format!("`{}`", class_or(ctx, &r.name, missing)),
                &format!("`{}`", r.module),
            ])
        })
        .collect();
    table(&["theorem", "statement", "steps", "class", "module"], &body)
}

fn divmod_counters(ctx: &Ctx) -> Result<String, String> {
    let mut body: Vec<Vec<String>> = Vec::new();
    for n in DIVMOD_COUNTERS {
        let r = ctx.row(n)?;
        body.push(row_of(&[&format!("`{n}`"), &cell(&r.stmt), &comma(r.steps), &comma(r.occ), &format!("`{}`", r.deriv)]));
    }
    Ok(table(&["theorem", "statement", "`steps()`", "`occurrences()`", "state"], &body))
}

fn bridge(ctx: &Ctx) -> Result<String, String> {
    let mut body: Vec<Vec<String>> = Vec::new();
    for n in BRIDGE {
        let r = ctx.row(n)?;
        body.push(row_of(&[&format!("`{n}`"), &format!("`{}`", r.place), &comma(r.occ), &comma(r.steps)]));
    }
    Ok(table(&["theorem", "place", "`Thm::occurrences`", "`Thm::steps`"], &body))
}

fn lowest(ctx: &Ctx) -> String {
    let mut v: Vec<&Row> = ctx.rows.iter().collect();
    v.sort_by(|a, b| a.steps.cmp(&b.steps).then(a.occ.cmp(&b.occ)).then(a.name.cmp(&b.name)));
    let body: Vec<Vec<String>> = v
        .iter()
        .take(14)
        .map(|r| row_of(&[&format!("`{}`", r.name), &cell(&r.stmt), &comma(r.steps), &comma(r.occ), &format!("`{}`", r.module)]))
        .collect();
    table(&["theorem", "statement", "steps", "occ", "module"], &body)
}

fn applied(ctx: &Ctx) -> String {
    let mut names: Vec<&String> = ctx.unclaimed.iter().filter(|(n, c)| c.as_str() == "applied" && ctx.at.contains_key(*n)).map(|(n, _)| n).collect();
    names.sort();
    let body: Vec<Vec<String>> = names
        .iter()
        .map(|n| {
            let r = &ctx.rows[ctx.at[*n]];
            row_of(&[&format!("`{n}`"), &cell(&r.stmt), &comma(r.steps), &format!("`{}`", r.module)])
        })
        .collect();
    table(&["theorem", "statement", "steps", "module"], &body)
}

fn division_rows(ctx: &Ctx) -> String {
    let mut v: Vec<&Row> = ctx.rows.iter().filter(|r| r.divmod).collect();
    v.sort_by(|a, b| a.name.cmp(&b.name));
    let body: Vec<Vec<String>> = v
        .iter()
        .map(|r| row_of(&[&format!("`{}`", r.name), &cell(&r.show), &cell(&r.stmt)]))
        .collect();
    table(&["theorem", "printed by `peano::show`", "the kernel's term"], &body)
}

// ---------------------------------------------------------------- the lines around the tables

/// The four defining relations, with the number of theorems the modules behind each one carry.
fn relations(ctx: &Ctx) -> String {
    let body: Vec<Vec<String>> = RELATIONS
        .iter()
        .map(|(relation, modules, mods)| {
            let n: usize = ctx.rows.iter().filter(|r| mods.iter().any(|m| &r.module == m)).count();
            let per: Vec<String> = mods
                .iter()
                .map(|m| format!("`{m}` {}", ctx.rows.iter().filter(|r| &r.module == m).count()))
                .collect();
            vec![relation.to_string(), modules.to_string(), format!("**{n}** ({})", per.join(", "))]
        })
        .collect();
    table(&["relation", "where the tree states it", "theorems in the modules that carry it"], &body)
}

/// How many theorems the four relations carry between them.
fn relation_total(ctx: &Ctx) -> usize {
    ctx.rows
        .iter()
        .filter(|r| RELATIONS.iter().any(|(_, _, mods)| mods.iter().any(|m| &r.module == m)))
        .count()
}

/// The one-line summary a domain section opens with.
fn domain_summary(ctx: &Ctx, mods: &[&str]) -> String {
    let rows: Vec<&Row> = ctx.rows.iter().filter(|r| mods.iter().any(|m| &r.module == m)).collect();
    let per: Vec<String> = mods
        .iter()
        .map(|m| format!("`{m}` {}", rows.iter().filter(|r| &r.module == m).count()))
        .collect();
    format!(
        "{} theorems: {}. Cost {} occurrences, {} records.",
        rows.len(),
        per.join(", "),
        comma(rows.iter().map(|r| r.occ).sum::<usize>()),
        comma(rows.iter().map(|r| r.steps).sum::<usize>()),
    )
}

/// The inline numbers the prose carries, each named so the prose cannot drift from the tree.
fn inline(ctx: &Ctx, name: &str) -> Result<Option<String>, String> {
    let v = match name {
        "n_theorems" => ctx.rows.len().to_string(),
        "n_rows" => ctx.rows.len().to_string(),
        "relation_total" => relation_total(ctx).to_string(),
        "relations" => relations(ctx),
        "n_modules" => ctx.modules().len().to_string(),
        "n_no_deriv" => ctx.count_state("no-derivation").to_string(),
        "steps_total" => comma(ctx.tot_steps()),
        "steps_measured" => comma(ctx.steps_of("emittable") + ctx.steps_of("hole")),
        "steps_tree" => comma(ctx.steps_of("no-derivation")),
        "occ_total" => comma(ctx.tot_occ()),
        "n_holes" => ctx.count_state("hole").to_string(),
        "n_holes_zero" => ctx.rows.iter().filter(|r| r.deriv == "hole" && r.hyps == 0).count().to_string(),
        "n_holes_rest" => ctx.rows.iter().filter(|r| r.deriv == "hole" && r.hyps > 0).count().to_string(),
        "n_emittable" => ctx.count_state("emittable").to_string(),
        "n_divmod" => ctx.rows.iter().filter(|r| r.divmod).count().to_string(),
        "n_unused" => ctx.unused().len().to_string(),
        "n_helpers" => ctx.helpers().len().to_string(),
        "n_claims" => ctx.claims().len().to_string(),
        "n_edges" => ctx.edges().to_string(),
        "n_assumptions" => ctx.tot_hyps().to_string(),
        "no_deriv_by_module" => {
            let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
            for r in ctx.rows.iter().filter(|r| r.deriv == "no-derivation") {
                *counts.entry(&r.module).or_default() += 1;
            }
            let mut v: Vec<(&str, usize)> = counts.into_iter().collect();
            v.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
            v.iter().map(|(m, n)| format!("`{m}` {n}")).collect::<Vec<_>>().join(", ")
        }
        "holes_list" => {
            let mut v: Vec<&str> = ctx.rows.iter().filter(|r| r.deriv == "hole").map(|r| r.name.as_str()).collect();
            v.sort();
            v.iter().map(|n| format!("`{n}`")).collect::<Vec<_>>().join(", ")
        }
        _ => return Ok(None),
    };
    Ok(Some(v))
}

// ---------------------------------------------------------------- rendering

fn repo_root() -> Result<PathBuf, String> {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    manifest
        .ancestors()
        .nth(2)
        .map(|p| p.to_path_buf())
        .ok_or_else(|| format!("cannot find the repository root above {}", manifest.display()))
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn render(template: &str, ctx: &Ctx) -> Result<String, String> {
    let mut out = String::new();
    for (i, line) in template.lines().enumerate() {
        let t = line.trim();
        if t.starts_with("<!-- check:") {
            continue;
        }
        // A line that is one placeholder and nothing else carries a table or a whole sentence;
        // a placeholder inside prose is filled where it stands.
        let whole = t.starts_with("{{") && t.ends_with("}}") && t.matches("{{").count() == 1;
        if whole {
            let name = &t[2..t.len() - 2];
            out.push_str(&fill(ctx, name).map_err(|e| format!("line {}: {e}", i + 1))?);
            out.push('\n');
            continue;
        }
        if !line.contains("{{") {
            out.push_str(line);
            out.push('\n');
            continue;
        }
        let mut filled = String::new();
        let mut rest = line;
        while let Some(open) = rest.find("{{") {
            filled.push_str(&rest[..open]);
            let Some(close) = rest[open..].find("}}") else {
                return Err(format!("line {}: a `{{{{` with no `}}}}`", i + 1));
            };
            let name = &rest[open + 2..open + close];
            filled.push_str(&fill(ctx, name).map_err(|e| format!("line {}: {e}", i + 1))?);
            rest = &rest[open + close + 2..];
        }
        filled.push_str(rest);
        out.push_str(&filled);
        out.push('\n');
    }
    Ok(out)
}

/// One placeholder, filled: a table, a domain summary, or an inline number.
fn fill(ctx: &Ctx, name: &str) -> Result<String, String> {
    if let Some(rest) = name.strip_prefix("table_") {
        let n: usize = rest.parse().map_err(|_| format!("bad placeholder `{name}`"))?;
        return match table_for(ctx, n)? {
            Some(t) => Ok(t),
            None => Err(format!("table {n} has no generator and is not in the template")),
        };
    }
    if let Some(rest) = name.strip_prefix("sum_") {
        let n: usize = rest.parse().map_err(|_| format!("bad placeholder `{name}`"))?;
        if !(7..=16).contains(&n) {
            return Err(format!("no domain for `{name}`"));
        }
        return Ok(domain_summary(ctx, DOMAINS[n - 7]));
    }
    if let Some(what) = name.strip_prefix("where:") {
        return place_of(ctx, what);
    }
    if let Some(what) = name.strip_prefix("occ:") {
        return Ok(comma(ctx.row(what)?.occ));
    }
    match inline(ctx, name)? {
        Some(v) => Ok(v),
        None => Err(format!("unknown placeholder `{name}`")),
    }
}

/// Where a definition the page names is declared: the file and line of the `fn` that defines
/// it, read from the tree every time the page is rendered.
///
/// This cell used to be typed. A line number typed into a generated file is the defect the
/// page exists to stop: when `element-to-region` moved `self_double` from 5781 to 6140 the
/// check went red, and `--write` could not fix it because the number was not the renderer's
/// to write. Now it is.
fn place_of(ctx: &Ctx, name: &str) -> Result<String, String> {
    let root = repo_root()?;
    let dir = root.join("crates/burhan/src");
    let mut entries: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|x| x.to_str()) == Some("rs"))
        .collect();
    entries.sort();
    let needle = format!("fn {name}(");
    let mut found: Vec<String> = Vec::new();
    for path in entries.iter() {
        let text = read(path)?;
        for (i, line) in text.lines().enumerate() {
            let t = line.trim_start();
            let t = t.strip_prefix("pub ").or_else(|| t.strip_prefix("pub(crate) ")).unwrap_or(t);
            if t.starts_with(&needle) || t.starts_with(&format!("fn {name}<")) {
                let file = path.file_name().and_then(|f| f.to_str()).unwrap_or("");
                found.push(format!("`{file}:{}`", i + 1));
            }
        }
    }
    match found.len() {
        1 => return Ok(found.remove(0)),
        0 => {}
        _ => return Err(format!("`{name}` is defined in {} places: {}", found.len(), found.join(", "))),
    }
    // Not a function: the kernel's own proposition forms are variants of `Prop`, and the page
    // names the type rather than a line.
    let kernel = read(&dir.join("kernel.rs"))?;
    if kernel.contains(&format!("{name}(")) {
        return Ok("`kernel.rs` (`Prop`)".to_string());
    }
    // A definition the proof language carries has no `fn` either: `fact` is a name an
    // environment defines, and the place to read it is the file that declares the environment.
    let mut files: Vec<String> = Vec::new();
    for path in entries.iter() {
        let text = read(path)?;
        // A test that names a symbol is not a place that defines it: artifact.rs builds
        // fact 0 in a round-trip test and defines nothing. Read the code, not the tests.
        let text = match text.find("#[cfg(test)]") {
            Some(at) => &text[..at],
            None => &text[..],
        };
        if text.contains(&format!("\"{name}\"")) {
            if let Some(f) = path.file_name().and_then(|f| f.to_str()) {
                files.push(f.to_string());
            }
        }
    }
    if files.len() == 1 {
        return Ok(format!("`{}`", files[0]));
    }
    let _ = ctx;
    Err(format!(
        "the page names `{name}`, and no `fn {name}`, no `Prop::{name}` and no environment declaring `{name}` is in the tree"
    ))
}

// ---------------------------------------------------------------- the reference tables

/// The rows of the table under `<!-- check:name -->` in the template, as cells.
fn marked_table(template: &str, name: &str) -> Result<Vec<Vec<String>>, String> {
    let marker = format!("<!-- check:{name} -->");
    let mut lines = template.lines().skip_while(|l| l.trim() != marker);
    if lines.next().is_none() {
        return Err(format!("the template has no `{marker}`"));
    }
    let mut rows = Vec::new();
    for line in lines {
        let t = line.trim();
        if !t.starts_with('|') {
            if rows.is_empty() {
                continue;
            }
            break;
        }
        let cells: Vec<String> = t.trim_matches('|').split('|').map(|c| c.trim().to_string()).collect();
        if cells.iter().all(|c| c.chars().all(|ch| ch == '-')) {
            continue;
        }
        rows.push(cells);
    }
    if rows.is_empty() {
        return Err(format!("`{marker}` is not followed by a table"));
    }
    rows.remove(0);
    Ok(rows)
}

fn unquote(s: &str) -> String {
    s.trim().trim_matches('`').trim().to_string()
}

/// The backticked tokens in a string.
fn ticked(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur: Option<String> = None;
    for c in s.chars() {
        match (c, cur.as_mut()) {
            ('`', None) => cur = Some(String::new()),
            ('`', Some(buf)) => {
                out.push(buf.clone());
                cur = None;
            }
            (c, Some(buf)) => buf.push(c),
            (_, None) => {}
        }
    }
    out
}

/// Every name a table lists, in the first column, with any `(args)` and `n` suffix removed.
fn names_in(rows: &[Vec<String>]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for r in rows {
        for tok in ticked(&r[0]) {
            for part in tok.split(',') {
                let part = part.trim();
                let base = part.split('(').next().unwrap_or(part).trim();
                let base = base.split(' ').next().unwrap_or(base).trim();
                if !base.is_empty() {
                    out.insert(base.to_string());
                }
            }
        }
    }
    out
}

/// Where a `file.rs:line` cell points, and whether the name is there.
fn place_exists(root: &Path, where_: &str, name: &str) -> Result<(), String> {
    let w = unquote(where_);
    let file = w.split(':').next().unwrap_or(&w).trim().to_string();
    let line: Option<usize> = w.split(':').nth(1).and_then(|l| l.parse().ok());
    if file.ends_with(".rs") {
        let path = root.join("crates/burhan/src").join(&file);
        let text = read(&path)?;
        if !text.contains(name) {
            return Err(format!("`{file}` does not mention `{name}`"));
        }
        if let Some(n) = line {
            let l = text.lines().nth(n - 1).unwrap_or("");
            if !l.contains(name) {
                return Err(format!("`{file}:{n}` does not mention `{name}`: it reads `{}`", l.trim()));
            }
        }
    }
    Ok(())
}

/// Every `.rs` file under `crates/burhan/src`, as one string: enough to say whether a name
/// the page mentions exists in the tree at all.
fn tree_source(root: &Path) -> Result<String, String> {
    let dir = root.join("crates/burhan/src");
    let mut out = String::new();
    let entries = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for e in entries.flatten() {
        let p = e.path();
        if p.extension().and_then(|x| x.to_str()) == Some("rs") {
            out.push_str(&read(&p)?);
        }
    }
    Ok(out)
}

/// The two-way check the page's reference tables stand on.
///
/// A table of names is only worth printing if a name cannot go missing from it and a name
/// cannot be invented in it. So each check runs both ways: the table against the tree, and
/// the tree against the table.
fn reference_checks(template: &str, ctx: &Ctx, root: &Path) -> Result<(), String> {
    let mut problems: Vec<String> = Vec::new();

    // The reference tables live in one of the two templates. A template that carries none of
    // the markers has nothing of this kind to check, and saying so is not a failure.
    if !template.contains("<!-- check:") {
        return Ok(());
    }

    // 1. The definitions, and the notation they are written with: every name the table lists
    //    is in the tree at the place it names, and every function a statement calls is one of
    //    the names the two definition tables or the environment table list.
    let defs = marked_table(template, "definitions")?;
    let notation = marked_table(template, "notation")?;
    for row in defs.iter().chain(notation.iter()) {
        for name in ticked(&row[0]) {
            let base = name.split('(').next().unwrap_or(&name).trim().to_string();
            let base = base.split(' ').next().unwrap_or(&base).trim().to_string();
            // A `where` cell that is a placeholder is the renderer's to fill: the check asks
            // that it resolves, not that it says what the template says.
            if row[1].starts_with("{{where:") {
                if let Err(e) = place_of(ctx, &base) {
                    problems.push(format!("table of definitions: {e}"));
                }
                continue;
            }
            if let Err(e) = place_exists(root, &row[1], &base) {
                problems.push(format!("table of definitions: {e}"));
            }
        }
    }
    let mut allowed: BTreeSet<String> = names_in(&defs);
    allowed.extend(names_in(&notation));
    for env in [burhan::c3::c3_environment(), burhan::c3::sign_environment(), burhan::kraft::kraft_environment()] {
        let Ok(env) = env else { continue };
        for sig in env.signatures() {
            for c in sig.ctors.iter() {
                allowed.insert(c.name.clone());
            }
        }
    }
    // The folds defined over the declared types are named in the prose beside the table, so
    // they are read from there rather than guessed.

    let theorem_names: BTreeSet<&str> = ctx.rows.iter().map(|r| r.name.as_str()).collect();
    let skip = ["S", "N", "and", "or", "witness", "forall", "exists"];
    let mut called: BTreeSet<String> = BTreeSet::new();
    for r in ctx.rows.iter() {
        for s in [&r.stmt, &r.under] {
            let mut prev = String::new();
            let chars: Vec<char> = s.chars().collect();
            let mut i = 0;
            while i < chars.len() {
                let c = chars[i];
                if c.is_alphanumeric() || c == '_' {
                    prev.push(c);
                    i += 1;
                    continue;
                }
                if c == '(' && !prev.is_empty() {
                    let word = prev.clone();
                    let numeric = word.chars().next().map(|c| c.is_numeric()).unwrap_or(true);
                    let small = word.chars().count() <= 2 || word.starts_with("__");
                    if !numeric && !small && !theorem_names.contains(word.as_str()) && !skip.contains(&word.as_str()) {
                        called.insert(word);
                    }
                }
                prev.clear();
                i += 1;
            }
        }
    }

    // 2. The declared types and their constructors are rendered from the environments the
    //    tree builds (`table 25`), so there is nothing to compare: the table cannot disagree
    //    with the tree, because the tree wrote it.

    // 2b. The folds over the declared types: the paragraph beside the table names every
    //     function the environments define, and no name that none of them defines.
    let mut env_fns: BTreeSet<String> = BTreeSet::new();
    for env in [burhan::c3::c3_environment(), burhan::c3::sign_environment(), burhan::kraft::kraft_environment()] {
        let Ok(env) = env else { continue };
        for f in env.functions() {
            env_fns.insert(f.name.clone());
        }
    }
    let mut page_fns: BTreeSet<String> = BTreeSet::new();
    if let Some(at) = template.lines().position(|l| l.contains("The folds defined over them, by name:")) {
        let para: String = template
            .lines()
            .skip(at)
            .take_while(|l| !l.trim().is_empty())
            .collect::<Vec<_>>()
            .join("\n");
        for t in ticked(&para) {
            page_fns.insert(t.split('(').next().unwrap_or(&t).trim().to_string());
        }
    } else {
        problems.push("the template no longer says which folds are defined over the declared types".to_string());
    }
    for f in env_fns.iter() {
        if !page_fns.contains(f) {
            problems.push(format!("the environments define `{f}` and the page's fold list does not name it"));
        }
        allowed.insert(f.clone());
    }
    // A name in the fold list that no environment defines is still a name the tree has to
    // carry somewhere: the proof files bind some of them, so the test is the source, not the
    // environment.
    let src_text = tree_source(root)?;
    for f in page_fns.iter() {
        if !env_fns.contains(f) && !src_text.contains(f.as_str()) {
            problems.push(format!("the page's fold list names `{f}`, and the tree does not define it"));
        }
        allowed.insert(f.clone());
    }
    for name in called.iter() {
        if !allowed.contains(name) {
            problems.push(format!("the statements call `{name}`, and no definition table lists it"));
        }
    }

    // 3. The modules, both ways against `catalogue::MODULES`, and against the domains the index
    //    is grouped into: a module in the tree and in no domain would drop out of the index.
    let owns = marked_table(template, "modules")?;
    let listed: BTreeSet<String> = owns.iter().map(|r| unquote(&r[0])).collect();
    for (module, _label, _) in MODULES.iter() {
        if !listed.contains(*module) {
            problems.push(format!("`catalogue::MODULES` has `{module}` and the module table does not"));
        }
        if !DOMAINS.iter().any(|d| d.contains(module)) {
            problems.push(format!("`{module}` registers theorems and no domain in the index lists it"));
        }
    }
    for m in listed.iter() {
        if !MODULES.iter().any(|(n, _, _)| n == m) {
            problems.push(format!("the module table lists `{m}`, which registers nothing"));
        }
    }
    for d in DOMAINS.iter() {
        for m in d.iter() {
            if !MODULES.iter().any(|(n, _, _)| n == m) {
                problems.push(format!("the index has a domain for `{m}`, which registers nothing"));
            }
        }
    }

    if problems.is_empty() {
        Ok(())
    } else {
        Err(format!("{} reference problem(s):\n  {}", problems.len(), problems.join("\n  ")))
    }
}

/// Every count in a hand-written document names the tree it was measured on.
///
/// The rule this enforces: a number in `docs/` that has no counter beside it is a number that
/// goes stale silently. A generated document does not need the rule - the renderer wrote the
/// number and `--check` compares it - so this reads the documents the renderer does not own,
/// finds a count next to one of the words a counter would be named by, and requires the
/// paragraph around it to carry a commit or say that it was measured. The paragraph, not the
/// line: a sentence says which tree once.
const COUNT_WORDS: [&str; 7] = ["theorems", "modules", "edges", "unused", "unregistered", "assumptions", "rows"];

fn stamped(root: &Path) -> Result<Vec<String>, String> {
    let dir = root.join("docs");
    let mut entries: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|x| x.to_str()) == Some("md"))
        .collect();
    entries.sort();
    let generated: Vec<String> = DOCS.iter().map(|(_, out)| out.rsplit('/').next().unwrap_or(out).to_string()).collect();
    let mut problems = Vec::new();
    for path in entries.iter() {
        let name = path.file_name().and_then(|f| f.to_str()).unwrap_or("");
        if generated.iter().any(|g| g == name) || name == "code-map.md" {
            continue;
        }
        let text = read(path)?;
        for para in text.split("\n\n") {
            let stamped = para.contains("measured") || para.contains("Measured");
            let has_commit = para
                .split(|c: char| !(c.is_ascii_alphanumeric()))
                .any(|w| w.len() >= 7 && w.chars().all(|c| c.is_ascii_hexdigit() || c == '_') && w.chars().any(|c| c.is_ascii_digit()));
            if stamped || has_commit {
                continue;
            }
            for (i, line) in para.lines().enumerate() {
                let _ = i;
                for word in COUNT_WORDS.iter() {
                    let mut rest = line;
                    while let Some(at) = rest.find(word) {
                        let before = rest[..at].trim_end();
                        let digits: String = before.chars().rev().take_while(|c| c.is_ascii_digit() || *c == ',').collect();
                        if !digits.is_empty() {
                            let num: String = digits.chars().rev().collect();
                            problems.push(format!("{}: `{num} {word}` and the paragraph does not say which tree it was measured on", name));
                        }
                        rest = &rest[at + word.len()..];
                    }
                }
            }
        }
    }
    Ok(problems)
}

// ---------------------------------------------------------------- the command

fn load(root: &Path) -> Result<Ctx, String> {
    let rows = burhan::library::rows()?;
    let mut at = BTreeMap::new();
    for (i, r) in rows.iter().enumerate() {
        at.insert(r.name.clone(), i);
    }
    let mut unclaimed = BTreeMap::new();
    let path = root.join("gates/matrix/unclaimed.tsv");
    if path.exists() {
        for line in read(&path)?.lines() {
            if line.starts_with('#') || line.trim().is_empty() {
                continue;
            }
            let f: Vec<&str> = line.split('\t').collect();
            if f.len() >= 2 {
                unclaimed.insert(f[0].to_string(), f[1].to_string());
            }
        }
    }
    let mut pin = BTreeMap::new();
    let mut pin_all = None;
    for line in read(&root.join("gates/catalogue.tsv"))?.lines() {
        if line.starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() >= 4 {
            let t = (f[1].parse().unwrap_or(0), f[2].parse().unwrap_or(0), f[3].parse().unwrap_or(0));
            if f[0] == "all" {
                pin_all = Some(t);
            } else {
                pin.insert(f[0].to_string(), t);
            }
        }
    }
    Ok(Ctx { rows, at, unclaimed, pin, pin_all })
}

/// The first lines where two renderings differ, for a failure that says what changed.
fn diff(want: &str, got: &str) -> String {
    let w: Vec<&str> = want.lines().collect();
    let g: Vec<&str> = got.lines().collect();
    let mut out = String::new();
    if w.len() != g.len() {
        out.push_str(&format!("the page is {} lines and renders to {} lines\n", w.len(), g.len()));
    }
    let mut shown = 0;
    for i in 0..w.len().max(g.len()) {
        let a = w.get(i).copied().unwrap_or("<end of file>");
        let b = g.get(i).copied().unwrap_or("<end of file>");
        if a != b {
            // A statement can be three thousand characters long, and five of those in a
            // failure message hide the line that moved. The first 160 characters say which
            // row it is.
            let clip = |t: &str| -> String {
                if t.chars().count() > 160 {
                    format!("{} ... ({} characters)", t.chars().take(160).collect::<String>(), t.chars().count())
                } else {
                    t.to_string()
                }
            };
            out.push_str(&format!("line {}:\n  page:     {}\n  rendered: {}\n", i + 1, clip(a), clip(b)));
            shown += 1;
            if shown == 5 {
                break;
            }
        }
    }
    out
}

pub fn run(args: &[String]) -> i32 {
    let mut check = false;
    let mut write = false;
    for a in args {
        match a.as_str() {
            "--check" => check = true,
            "--write" => write = true,
            "--help" | "-h" => {
                eprintln!("xtask library --check    render `docs/burhan-library.md` and `docs/one-relation.md` from the tree and compare both byte for byte");
                eprintln!("xtask library --write    write them (never in CI: a regenerated page hides a change)");
                return 0;
            }
            other => {
                eprintln!("xtask library: unknown argument `{other}`");
                return 2;
            }
        }
    }
    if !check && !write {
        eprintln!("xtask library: pass --check or --write");
        return 2;
    }
    let root = match repo_root() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("xtask library: {e}");
            return 2;
        }
    };
    let ctx = match load(&root) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("xtask library: {e}");
            return 1;
        }
    };
    // Both documents, in the order they are declared: rendered, then written or compared.
    let mut failures = 0;
    for (template_path, out_path) in DOCS.iter() {
        let template = match read(&root.join(template_path)) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("xtask library: {e}");
                failures += 1;
                continue;
            }
        };
        if let Err(e) = reference_checks(&template, &ctx, &root) {
            eprintln!("xtask library: {e}");
            failures += 1;
            continue;
        }
        let page = match render(&template, &ctx) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("xtask library: {e}");
                failures += 1;
                continue;
            }
        };
        let path = root.join(out_path);
        if write {
            if let Err(e) = std::fs::write(&path, &page) {
                eprintln!("xtask library: {}: {e}", path.display());
                failures += 1;
                continue;
            }
            println!("wrote {out_path}: {} lines", page.lines().count());
            continue;
        }
        match read(&path) {
            Ok(existing) if existing == page => {
                println!("{out_path}: {} lines, every number from the tree", page.lines().count());
            }
            Ok(existing) => {
                eprintln!("{out_path} does not match the tree: run `cargo xtask library --write` and read the change");
                eprintln!("{}", diff(&existing, &page));
                failures += 1;
            }
            Err(e) => {
                eprintln!("xtask library: {e}");
                failures += 1;
            }
        }
    }
    if !write {
        match stamped(&root) {
            Ok(problems) if problems.is_empty() => {}
            Ok(problems) => {
                eprintln!("xtask library: {} count(s) in `docs/` do not name the tree they were measured on:", problems.len());
                for p in problems.iter() {
                    eprintln!("  {p}");
                }
                eprintln!("name the commit in the paragraph, or say it was measured; a count with no counter is not a number this repository can hold");
                failures += 1;
            }
            Err(e) => {
                eprintln!("xtask library: {e}");
                failures += 1;
            }
        }
    }
    if failures > 0 { 1 } else { 0 }
}
