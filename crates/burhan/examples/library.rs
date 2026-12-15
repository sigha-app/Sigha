//! The library page, generated from the tree.
//!
//! `cargo run -p burhan --example library -- <out.md>` writes `docs/burhan-library.md`.
//! Stage 1 of the port: measure every registered theorem and resolve the graph, then dump an
//! intermediate TSV so the numbers can be compared with the page before the renderer lands.

use burhan::catalogue::MODULES;
use burhan::kernel::{Expr, Prop};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

fn clean(s: &str) -> String { s.replace(['\t', '\n'], " ") }

fn se(e: &Expr) -> String {
    match e {
        Expr::Var(v) => v.clone(),
        Expr::Lit(n) => n.to_string(),
        Expr::Succ(a) => format!("S({})", se(a)),
        Expr::Apply(h, args) => format!("{}({})", se(h), args.iter().map(se).collect::<Vec<_>>().join(", ")),
        Expr::App(f, args) | Expr::Sym(f, args) => format!("{}({})", f, args.iter().map(se).collect::<Vec<_>>().join(", ")),
        Expr::Add(a, b) => format!("({} + {})", se(a), se(b)),
        Expr::Mul(a, b) => format!("({} * {})", se(a), se(b)),
    }
}

/// `peano::show`, except that the division relation keeps the successor of its remainder.
fn faithful(p: &Prop) -> String {
    if let Some((a, k, q, r, w)) = burhan::divmod::unpack(p) {
        return format!("{} = {} * {} + {} and S({}) + {} = {}",
                       se(&a), se(&q), se(&k), se(&r), se(&r), se(&w), se(&k));
    }
    match p {
        Prop::Eq(a, b) => format!("{} = {}", se(a), se(b)),
        Prop::Le(a, b, k) => format!("{} <= {} (witness {})", se(a), se(b), se(k)),
        Prop::Imp(a, b) => format!("({} -> {})", faithful(a), faithful(b)),
        Prop::Or(a, b) => format!("({} or {})", faithful(a), faithful(b)),
        Prop::And(a, b) => format!("({} and {})", faithful(a), faithful(b)),
        Prop::False => "false".to_string(),
        Prop::All(x, b) => format!("forall {}. {}", x, faithful(b)),
        Prop::AllOf(d, xs, b) => format!("forall ({} : {}). {}", xs.join(" "), d, faithful(b)),
        Prop::Exists(x, b) => format!("exists {}. {}", x, faithful(b)),
        Prop::Pow(a, b, c) => format!("{} ^ {} = {}", se(a), se(b), se(c)),
        Prop::ZEq(a, b, c, d) => format!("({} - {}) = ({} - {})", se(a), se(b), se(c), se(d)),
    }
}

fn has_divmod(p: &Prop) -> bool {
    if burhan::divmod::unpack(p).is_some() { return true; }
    match p {
        Prop::Eq(a, b) => has_divmod_e(a) || has_divmod_e(b),
        Prop::Le(a, b, k) => has_divmod_e(a) || has_divmod_e(b) || has_divmod_e(k),
        Prop::Imp(a, b) | Prop::Or(a, b) | Prop::And(a, b) => has_divmod(a) || has_divmod(b),
        Prop::All(_, b) => has_divmod(b),
        Prop::AllOf(_, _, b) => has_divmod(b),
        Prop::Exists(_, b) => has_divmod(b),
        Prop::Pow(a, b, c) => has_divmod_e(a) || has_divmod_e(b) || has_divmod_e(c),
        Prop::ZEq(a, b, c, d) => has_divmod_e(a) || has_divmod_e(b) || has_divmod_e(c) || has_divmod_e(d),
        Prop::False => false,
    }
}

fn has_divmod_e(_e: &Expr) -> bool { false }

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

fn main() {
    let root = std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| "crates/burhan".into());
    let src = format!("{root}/src/");
    let out_path = std::env::args().nth(1).unwrap_or_else(|| "/tmp/library-rows.tsv".into());

    // 1. measure every registered theorem
    let mut rows: Vec<(String, String, usize, usize, usize, usize, String, String, String, String, String)> = Vec::new();
    for (module, list) in MODULES.iter() {
        let entries = match list() { Ok(v) => v, Err(e) => { eprintln!("{module}: {e:?}"); continue; } };
        for (name, thm) in entries.iter() {
            let prop = thm.concl();
            let under: Vec<String> = thm.hyps().iter().map(faithful).collect();
            rows.push((
                module.to_string(),
                name.to_string(),
                thm.occurrences(),
                thm.steps(),
                thm.goal_size(),
                thm.hyps().len(),
                faithful(&prop),
                under.join("; "),
                thm.derivation_state().to_string(),
                thm.prover_backed().to_string(),
                if has_divmod(&prop) { "1".into() } else { "0".into() },
            ));
        }
    }

    // 2. the graph
    let mut files: Vec<(String, String, String)> = Vec::new(); // module, text, masked
    let mut names: Vec<String> = Vec::new();
    if let Ok(dir) = std::fs::read_dir(&src) {
        for e in dir.flatten() {
            let p = e.path();
            if p.extension().and_then(|x| x.to_str()) != Some("rs") { continue; }
            let module = p.file_stem().unwrap().to_str().unwrap().to_string();
            let text = std::fs::read_to_string(&p).unwrap();
            let masked = mask(&text);
            names.push(module.clone());
            files.push((module, text, masked));
        }
    }
    names.sort();
    let mut defs: BTreeMap<String, Vec<Def>> = BTreeMap::new();
    for (module, _t, masked) in files.iter() {
        for d in find_defs(module, masked) {
            defs.entry(d.name.clone()).or_default().push(d);
        }
    }
    let mut registered: BTreeMap<String, Vec<(String, String, usize)>> = BTreeMap::new();
    for (module, text, masked) in files.iter() {
        let r = registered_in(text, masked, module);
        if !r.is_empty() { registered.insert(module.clone(), r); }
    }
    let mut thm_of: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();
    let mut callee_of: BTreeMap<(String, String), ((String, String), (String, usize))> = BTreeMap::new();
    let mut unresolved = 0usize;
    for (module, entries) in registered.iter() {
        for (name, expr, line) in entries.iter() {
            let r = resolve(expr, module, &defs);
            let Some((cmod, cfn)) = r else { unresolved += 1; if unresolved <= 8 { eprintln!("UNRESOLVED {module} {name} :: {}", &expr[..expr.len().min(120)]); } continue };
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
    for ((module, name), ((cmod, cfn), place)) in callee_of.iter() {
        let d = walk(cmod, cfn, &thm_of, &defs, &masked_of);
        deps_of.insert(name.clone(), d);
        let _ = (module, place);
    }
    // callers: any function outside its own definition, derived() and report()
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

    let mut out = String::new();
    for (module, name, occ, steps, gs, hyps, stmt, under, deriv, pb, dm) in rows.iter() {
        let deps = deps_of.get(name).cloned().unwrap_or_default().join(", ");
        let used: Vec<String> = deps_of.iter().filter(|(_k, v)| v.iter().any(|x| x == name)).map(|(k, _v)| k.clone()).collect();
        let cs: Vec<String> = callers.get(name).map(|s| s.iter().map(|(m, f)| format!("{m}::{f}")).collect()).unwrap_or_default();
        writeln!(out, "{module}\t{name}\t{occ}\t{steps}\t{gs}\t{hyps}\t{deriv}\t{pb}\t{dm}\t{}\t{}\t{}\t{}",
                 clean(stmt), clean(under), deps, used.join(", ")).unwrap();
        let _ = cs;
    }
    std::fs::write(&out_path, out).unwrap();
    eprintln!("rows {} unresolved {} defs {} thm_of {} registered {}", rows.len(), unresolved, defs.values().map(|v| v.len()).sum::<usize>(), thm_of.len(), registered.len());
    for (m, es) in registered.iter() {
        if m == "eisenstein" || m == "trig" { eprintln!("entries in {m}: {}", es.len()); }
    }
    eprintln!("probe divmod_identity deps {:?}", deps_of.get("divmod_identity"));
    eprintln!("probe callers mul_one {}", callers.get("mul_one").map(|s| s.len()).unwrap_or(0));
    for probe in ["align", "brahma", "distance_le_of_region"] {
        if let Some(ds) = defs.get(probe) {
            for d in ds {
                let calls = calls_in(masked_of.get(&d.module).map(|s| s.as_str()).unwrap_or(""), d.body);
                eprintln!("probe {probe} in {} body {}..{} calls {:?}", d.module, d.body.0, d.body.1, &calls[..calls.len().min(14)]);
            }
        }
        let reg = registered.values().flatten().find(|(n, _e, _l)| n == probe);
        if let Some((_n, e, l)) = reg {
            eprintln!("probe {probe} entry line {l} expr {} -> resolve {:?}", &e[..e.len().min(80)], resolve(e, "eisenstein", &defs));
        }
        eprintln!("probe {probe} walk {:?}", deps_of.get(probe));
    }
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
