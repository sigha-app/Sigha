//! The library page, generated from the tree.
//!
//! `cargo xtask library --check` holds `docs/burhan-library.md` to what this module renders, and
//! `cargo xtask library --write` regenerates it. The page is built from two things: the rows below
//! (every registered theorem, rebuilt through the kernel) and the template that carries the prose.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::catalogue::MODULES;
use crate::kernel::{Term, Prop};





#[allow(dead_code)]
pub(crate) fn clean(s: &str) -> String { s.replace(['\t', '\n'], " ") }

fn se(e: &Term) -> String {
    match e {
        Term::Var(v) => v.clone(),
        Term::Lit(n) => n.to_string(),
        Term::Name(n) => n.clone(),
        Term::Succ(a) => format!("S({})", se(a)),
        Term::App(f, args) => {
            format!("{}({})", se(f), args.iter().map(se).collect::<Vec<_>>().join(", "))
        }
    }
}

/// `peano::show`, except that the division relation keeps the successor of its remainder.
fn faithful(p: &Prop) -> String {
    if let Some((a, k, q, r, w)) = crate::divmod::unpack(p) {
        return format!("{} = {} * {} + {} and S({}) + {} = {}",
                       se(&a), se(&q), se(&k), se(&r), se(&r), se(&w), se(&k));
    }
    match p {
        Prop::Eq(a, b) => format!("{} = {}", se(a), se(b)),
        Prop::Imp(a, b) => format!("({} -> {})", faithful(a), faithful(b)),
        Prop::Or(a, b) => format!("({} or {})", faithful(a), faithful(b)),
        Prop::And(a, b) => format!("({} and {})", faithful(a), faithful(b)),
        Prop::False => "false".to_string(),
        Prop::All(x, b) => format!("forall {}. {}", x, faithful(b)),
        Prop::Exists(x, b) => format!("exists {}. {}", x, faithful(b)),
        Prop::Call(name, args) => {
            format!("{}({})", name, args.iter().map(se).collect::<Vec<_>>().join(", "))
        }
    }
}

fn has_divmod(p: &Prop) -> bool {
    if crate::divmod::unpack(p).is_some() { return true; }
    match p {
        Prop::Eq(a, b) => has_divmod_e(a) || has_divmod_e(b),
        Prop::Imp(a, b) | Prop::Or(a, b) | Prop::And(a, b) => has_divmod(a) || has_divmod(b),
        Prop::All(_, b) => has_divmod(b),
        Prop::Exists(_, b) => has_divmod(b),
        Prop::Call(_, args) => args.iter().any(has_divmod_e),
        Prop::False => false,
    }
}

fn has_divmod_e(_e: &Term) -> bool { false }

// ---------------------------------------------------------------- source parsing

/// Blank out comments and string literals, keeping every byte offset.
fn mask(text: &str) -> String {
    let b: Vec<char> = text.chars().collect();
    let mut out = b.clone();
    let n = b.len();
    let mut i = 0;
    while i < n {
        if b[i] == '/' && i + 1 < n && b[i + 1] == '/' {
            while i < n && b[i] != '\n' { out[i] = ' '; i += 1; }
        } else if b[i] == '/' && i + 1 < n && b[i + 1] == '*' {
            let mut depth = 1;
            out[i] = ' '; out[i + 1] = ' '; i += 2;
            while i < n && depth > 0 {
                if b[i] == '/' && i + 1 < n && b[i + 1] == '*' { depth += 1; out[i] = ' '; out[i + 1] = ' '; i += 2; }
                else if b[i] == '*' && i + 1 < n && b[i + 1] == '/' { depth -= 1; out[i] = ' '; out[i + 1] = ' '; i += 2; }
                else { if b[i] != '\n' { out[i] = ' '; } i += 1; }
            }
        } else if b[i] == '"' {
            out[i] = ' '; i += 1;
            while i < n && b[i] != '"' {
                if b[i] == '\\' { out[i] = ' '; i += 1; if i < n { out[i] = ' '; i += 1; } continue; }
                if b[i] != '\n' { out[i] = ' '; }
                i += 1;
            }
            if i < n { out[i] = ' '; i += 1; }
        } else {
            i += 1;
        }
    }
    out.into_iter().collect()
}

struct Def { module: String, name: String, line: usize, body: (usize, usize) }

fn find_defs(module: &str, masked: &str) -> Vec<Def> {
    let bytes: Vec<char> = masked.chars().collect();
    let mut defs = Vec::new();
    let mut i = 0;
    let n = bytes.len();
    let mut line = 1usize;
    while i < n {
        if bytes[i] == '\n' { line += 1; i += 1; continue; }
        // look for "fn name(" at a token boundary
        if bytes[i] == 'f' && i + 2 < n && bytes[i + 1] == 'n' && (i == 0 || !is_ident(bytes[i - 1])) {
            let mut j = i + 2;
            while j < n && bytes[j] == ' ' { j += 1; }
            let start = j;
            while j < n && is_ident(bytes[j]) { j += 1; }
            if j > start && j < n && (bytes[j] == '(' || bytes[j] == '<') {
                let name: String = bytes[start..j].iter().collect();
                // the body: from the first '{' after the signature to its match
                let mut k = j;
                while k < n && bytes[k] != '{' { k += 1; }
                if k < n {
                    let mut depth = 0usize;
                    let mut e = k;
                    while e < n {
                        if bytes[e] == '{' { depth += 1; }
                        else if bytes[e] == '}' { depth -= 1; if depth == 0 { break; } }
                        e += 1;
                    }
                    defs.push(Def { module: module.to_string(), name, line, body: (k, e) });
                    // The body is skipped whole, so the newlines inside it have to be
                    // counted here: a jump that forgot them made every later line number in
                    // the file too small, and the page's `where` column pointed at the wrong
                    // line of the right file.
                    line += bytes[i..e].iter().filter(|c| **c == '\n').count();
                    i = e;
                    continue;
                }
            }
        }
        i += 1;
    }
    defs
}

fn is_ident(c: char) -> bool { c.is_alphanumeric() || c == '_' }

/// The calls in `text[range]`, in source order, innermost call included.
fn calls_in(text: &str, range: (usize, usize)) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut i = range.0;
    while i < range.1 && i < chars.len() {
        if is_ident(chars[i]) && (i == 0 || !is_ident(chars[i - 1])) {
            let start = i;
            while i < chars.len() && is_ident(chars[i]) { i += 1; }
            let name: String = chars[start..i].iter().collect();
            let mut j = i;
            while j < chars.len() && chars[j] == ' ' { j += 1; }
            if j < chars.len() && chars[j] == '(' && !name.chars().next().unwrap().is_numeric() {
                out.push(name);
            }
            continue;
        }
        i += 1;
    }
    out
}

/// The `("name", expression)` entries of a module's `derived()` list.
fn registered_in(text: &str, _masked: &str, module: &str) -> Vec<(String, String, usize)> {
    // The entries are string literals, which `mask` blanks, so this reads the original text.
    let mut out = Vec::new();
    let chars: Vec<char> = text.chars().collect();
    // `text.find` gives a byte offset; every index below is a char index, so the pattern is
    // found in the char vector. A file with one non-ASCII byte before the list made the two
    // disagree and the parse came back empty.
    let pat: Vec<char> = "pub fn derived()".chars().collect();
    let mut pos = None;
    for s in 0..chars.len().saturating_sub(pat.len()) {
        if chars[s..s + pat.len()] == pat[..] { pos = Some(s); break; }
    }
    let Some(pos) = pos else { return out };
    let mut i = pos;
    while i < chars.len() && chars[i] != '{' { i += 1; }
    let open = i;
    let mut depth = 0usize;
    let mut close = i;
    while close < chars.len() {
        if chars[close] == '{' { depth += 1; }
        else if chars[close] == '}' { depth -= 1; if depth == 0 { break; } }
        close += 1;
    }
    // entries: ( "name" , <expr> ) at depth 1
    let mut k = open;
    let mut line = 1 + text[..pos].matches('\n').count();
    while k < close {
        if chars[k] == '\n' { line += 1; }
        if chars[k] == '(' {
            // read "name"
            let mut j = k + 1;
            while j < close && chars[j].is_whitespace() { j += 1; }
            if j < close && chars[j] == '"' {
                let s = j + 1;
                let mut e = s;
                while e < close && chars[e] != '"' { e += 1; }
                let name: String = chars[s..e].iter().collect();
                // the expression runs to the matching ')'
                let mut d = 0usize;
                let mut m = k;
                while m < close {
                    if chars[m] == '(' { d += 1; }
                    else if chars[m] == ')' { d -= 1; if d == 0 { break; } }
                    m += 1;
                }
                let expr: String = chars[k..=m.min(close)].iter().collect();
                // an entry is `("name", <expression>)`; `("x")` is a tuple, not an entry
                let mut after = e + 1;
                while after < close && chars[after].is_whitespace() { after += 1; }
                if after < close && chars[after] == ',' {
                    out.push((name, expr, line));
                }
                k = m + 1;
                continue;
            }
        }
        k += 1;
    }
    let _ = module;
    out
}

/// One row of the library index: a registered theorem, measured, with its place in the graph.
pub struct Row {
    pub module: String,
    pub name: String,
    /// Rule applications, counted once per use: `recorder::occurrences`.
    ///
    /// Retired at `92a49986` when the derivation went, restored with it when the
    /// recorder returned at `98dc737d`. Same name, same meaning.
    pub occ: usize,
    /// The derivation's state: `recorder::emission`, one of `emittable`,
    /// `hole` and `no-derivation`.
    ///
    /// Retired at `92a49986`, restored with it when the recorder returned.
    pub deriv: String,
    /// Whether a search closed part of this derivation: the row a search built, not
    /// one somebody wrote. Retired at `92a49986`, restored with the recorder.
    pub prover_backed: bool,
    pub steps: usize,
    pub gs: usize,
    pub hyps: usize,
    pub stmt: String,
    /// The same conclusion printed by `peano::show`: the two printers side by side, so the
    /// division rows can show what the kernel prints against what the term holds.
    pub show: String,
    pub under: String,
    pub divmod: bool,
    pub deps: Vec<String>,
    pub used: Vec<String>,
    pub callers: Vec<(String, String)>,
    pub place: String,
}

/// Every registered theorem, rebuilt through the kernel, with its dependencies resolved from the
/// source: the whole index the page is made of.
/// One entry's script, by name: the body the interpreter runs, without the header
/// lines (`===`, `source:`, `state:`, `why:`) it never sees.
///
/// A proof lives in the library and nowhere else, so a test that runs a proof reads
/// it from here rather than carrying a second copy of the text.
pub fn script(name: &str) -> Option<String> {
    let library = include_str!("../library.proofs");
    let entry = library
        .split("=== ")
        .find(|e| e.starts_with(name) && e[name.len()..].starts_with('\n'))?;
    let body: Vec<&str> = entry
        .lines()
        .skip(1)
        .filter(|l| !l.starts_with("source: ") && !l.starts_with("state: ") && !l.starts_with("why: "))
        .collect();
    Some(body.join("\n") + "\n")
}

pub fn rows() -> Result<Vec<Row>, String> {
    let src = source_dir()?;

    // `occ` and `deriv` are the recorder's numbers, not the `Thm`'s: they were retired
    // with the derivation at `92a49986` and restored when `98dc737d` gave it back.
    let mut measured: Vec<(String, String, usize, usize, usize, String, String, String, bool, usize, String, bool)> = Vec::new();
    for (module, _label, list) in MODULES.iter() {
        let entries = match list() { Ok(v) => v, Err(e) => return Err(format!("{module}: {e:?}")) };
        for (name, thm) in entries.iter() {
            let prop = thm.concl();
            let under: Vec<String> = thm.hyps().iter().map(faithful).collect();
            measured.push((
                module.to_string(), name.to_string(), thm.steps(),
                thm.goal_size(), thm.hyps().len(), faithful(prop),
                crate::peano::show(prop), under.join("; "), has_divmod(prop),
                crate::recorder::occurrences(thm),
                crate::recorder::emission(thm).to_string(),
                thm.rule_uses().iter().any(|(rule, _)| *rule == "search"),
            ));
        }
    }

    let mut files: Vec<(String, String, String)> = Vec::new();
    let dir = std::fs::read_dir(&src).map_err(|e| format!("{src}: {e}"))?;
    for e in dir.flatten() {
        let p = e.path();
        if p.extension().and_then(|x| x.to_str()) != Some("rs") { continue; }
        let module = p.file_stem().unwrap().to_str().unwrap().to_string();
        let text = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        let masked = mask(&text);
        files.push((module, text, masked));
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    if files.is_empty() {
        return Err(format!(
            "{src}: no module read. The index is made of the modules themselves, and a directory \
             with none of them in it renders every row with no place and no dependencies - a page \
             of zeros that reads like a measurement"
        ));
    }

    let mut defs: BTreeMap<String, Vec<Def>> = BTreeMap::new();
    for (module, _t, masked) in files.iter() {
        for d in find_defs(module, masked) {
            defs.entry(d.name.clone()).or_default().push(d);
        }
    }
    if defs.is_empty() {
        return Err(format!(
            "{src}: the modules name no definition. The dependencies and the places are read off \
             them, and a scan that finds none is an empty page, not a tree without definitions"
        ));
    }
    let mut registered: BTreeMap<String, Vec<(String, String, usize)>> = BTreeMap::new();
    for (module, text, masked) in files.iter() {
        let r = registered_in(text, masked, module);
        if !r.is_empty() { registered.insert(module.clone(), r); }
    }
    let mut thm_of: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();
    let mut callee_of: BTreeMap<(String, String), ((String, String), (String, usize))> = BTreeMap::new();
    for (module, entries) in registered.iter() {
        for (name, expr, line) in entries.iter() {
            let Some((cmod, cfn)) = resolve(expr, module, &defs) else { continue };
            thm_of.entry((cmod.clone(), cfn.clone())).or_default().insert(name.clone());
            let place = if cmod == "kernel" {
                (module.clone(), *line)
            } else {
                let d = defs.get(&cfn).and_then(|v| v.iter().find(|d| &d.module == &cmod));
                (cmod.clone(), d.map(|d| d.line).unwrap_or(*line))
            };
            callee_of.insert((module.clone(), name.clone()), ((cmod, cfn), place));
        }
    }
    let masked_of: HashMap<String, String> = files.iter().map(|(m, _t, k)| (m.clone(), k.clone())).collect();
    let mut deps_of: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut place_of: BTreeMap<String, String> = BTreeMap::new();
    for ((_module, name), ((cmod, cfn), (pmod, pline))) in callee_of.iter() {
        deps_of.insert(name.clone(), walk(cmod, cfn, &thm_of, &defs, &masked_of));
        place_of.insert(name.clone(), format!("{pmod}.rs:{pline}"));
    }
    if deps_of.is_empty() {
        return Err(format!(
            "{src}: no theorem's dependencies were resolved, so every row would render an empty \
             `depends on` and a `where` with no file in it"
        ));
    }
    let mut callers: BTreeMap<String, BTreeSet<(String, String)>> = BTreeMap::new();
    for (module, _t, masked) in files.iter() {
        for d in defs.values().flatten().filter(|d| &d.module == module) {
            if d.name == "derived" || d.name == "report" { continue; }
            for c in calls_in(masked, d.body) {
                if c != d.name {
                    callers.entry(c).or_default().insert((module.clone(), d.name.clone()));
                }
            }
        }
    }

    let mut out = Vec::new();
    for (module, name, steps, gs, hyps, stmt, show, under, dm, occ, deriv, prover) in measured.into_iter() {
        let deps = deps_of.get(&name).cloned().unwrap_or_default();
        let used: Vec<String> = deps_of.iter().filter(|(_k, v)| v.iter().any(|x| x == &name)).map(|(k, _v)| k.clone()).collect();
        let cs: Vec<(String, String)> = callers.get(&name).map(|s| s.iter().cloned().collect()).unwrap_or_default();
        out.push(Row {
            module, name: name.clone(), steps, gs, hyps, stmt, show, under, occ, deriv, prover_backed: prover,
            divmod: dm, deps, used, callers: cs,
            place: place_of.get(&name).cloned().unwrap_or_default(),
        });
    }
    Ok(out)
}

/// The directory `rows()` reads the modules from.
///
/// It used to be `CARGO_MANIFEST_DIR` and nothing else, read at run time: that variable names the
/// crate that is *running*, so `cargo xtask library --check` looked in `crates/xtask/src`, which
/// is a directory full of Rust, and the scan found no theorem in it. The page then rendered zero
/// dependencies and an empty `where` for every row, took four times as long, and printed
/// `every number from the tree`. The variable is trusted only when it names burhan's own crate,
/// and a directory is accepted only when the modules are in it; anything else is refused here
/// rather than rendered as a zero.
fn source_dir() -> Result<String, String> {
    let mut candidates: Vec<std::path::PathBuf> = Vec::new();
    if let Some(dir) = std::env::var_os("CARGO_MANIFEST_DIR") {
        let p = std::path::PathBuf::from(dir);
        if p.file_name().and_then(|x| x.to_str()) == Some("burhan") {
            candidates.push(p.join("src"));
        }
    }
    // From the directory the command was run in, and from every directory above it: the
    // repository root is where `crates/burhan/src` is, and a run from a subdirectory used
    // to read that subdirectory's `src` instead.
    if let Ok(cwd) = std::env::current_dir() {
        for dir in cwd.ancestors() {
            candidates.push(dir.join("crates/burhan/src"));
        }
    }
    let mut tried: Vec<String> = Vec::new();
    for c in candidates {
        if c.join("peano.rs").is_file() && c.join("eisenstein.rs").is_file() {
            let mut s = c.to_string_lossy().into_owned();
            if !s.ends_with('/') {
                s.push('/');
            }
            return Ok(s);
        }
        tried.push(c.display().to_string());
    }
    Err(format!(
        "burhan's source is not at {}. The index is read from the modules themselves, and a \
         directory that does not hold them renders zero rows, so this is an error and not a page",
        tried.join(" or ")
    ))
}

fn resolve(expr: &str, module: &str, defs: &BTreeMap<String, Vec<Def>>) -> Option<(String, String)> {
    // explicit `crate::mod::fn(`
    if let Some(p) = expr.find("crate::") {
        let rest = &expr[p + 7..];
        if let Some(q) = rest.find("::") {
            let m = &rest[..q];
            let after = &rest[q + 2..];
            let end = after.find(|c: char| !is_ident(c)).unwrap_or(after.len());
            let f = &after[..end];
            if let Some(v) = defs.get(f) {
                if v.iter().any(|d| d.module == m) {
                    return Some((m.to_string(), f.to_string()));
                }
            }
        }
    }
    let names = calls_in(expr, (0, expr.len()));
    for n in names.iter().rev() {
        if let Some(v) = defs.get(n) {
            if v.iter().any(|d| d.module == module) {
                return Some((module.to_string(), n.clone()));
            }
        }
    }
    for n in names.iter() {
        if let Some(v) = defs.get(n) {
            if v.len() == 1 {
                return Some((v[0].module.clone(), n.clone()));
            }
        }
    }
    None
}

fn walk(start_mod: &str, start_fn: &str,
        thm_of: &BTreeMap<(String, String), BTreeSet<String>>,
        defs: &BTreeMap<String, Vec<Def>>,
        masked: &HashMap<String, String>) -> Vec<String> {
    let mut out: BTreeSet<String> = BTreeSet::new();
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
    let mut queue: Vec<(String, String)> = vec![(start_mod.to_string(), start_fn.to_string())];
    while let Some((m, f)) = queue.pop() {
        if !seen.insert((m.clone(), f.clone())) { continue; }
        if m != start_mod || f != start_fn {
            if let Some(names) = thm_of.get(&(m.clone(), f.clone())) {
                if names.contains(&f) { out.insert(f.clone()); } else { out.extend(names.iter().cloned()); }
                continue;
            }
        }
        let Some(text) = masked.get(&m) else { continue };
        let Some(ds) = defs.get(&f) else { continue };
        for d in ds.iter().filter(|d| d.module == m) {
            for call in calls_in(text, d.body) {
                if defs.get(&call).map(|v| v.iter().any(|x| x.module == m)).unwrap_or(false) {
                    queue.push((m.clone(), call.clone()));
                    continue;
                }
                if let Some(v) = defs.get(&call) {
                    for other in v.iter().filter(|x| x.module != m) {
                        if thm_of.contains_key(&(other.module.clone(), call.clone())) {
                            queue.push((other.module.clone(), call.clone()));
                        }
                    }
                }
            }
        }
    }
    out.remove(start_fn);
    out.into_iter().collect()
}
