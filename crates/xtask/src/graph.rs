//! `cargo xtask graph`: what depends on what, at two levels.
//!
//! An edge here is a dependency, not a mention of a name. The crate level comes
//! from `cargo metadata`, which resolves it; the module level comes from the
//! `mod` and `use` lines in the tree, resolved to a file that exists.
//!
//! What this graph cannot see is printed with the summary: a module a macro
//! generates, a `#[path]` that points outside the crate, code behind a `cfg` this
//! run did not enable, a glob import, and dispatch through a trait object. Every
//! one of them makes the graph smaller than the truth, and a summary that does
//! not say so reads as complete.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::map::{self, out, Sources, Tree};
use crate::scan::mask;

pub fn graph_run(args: &[String]) -> i32 {
    let root = crate::map::root_of(args);
    let dependents = args
        .iter()
        .position(|a| a == "--dependents")
        .and_then(|i| args.get(i + 1))
        .map(|a| a.as_str());

    let graph = match build(&root) {
        Ok(g) => g,
        Err(e) => {
            eprintln!("xtask graph: {e}");
            return 2;
        }
    };

    let ra = args.iter().any(|a| a == "--via-rust-analyzer");
    let symbol = args
        .iter()
        .position(|a| a == "--symbol")
        .and_then(|i| args.get(i + 1))
        .map(|a| a.as_str());
    if let Some(what) = dependents {
        if ra {
            let joined = root.join(what);
            let path = if joined.is_file() { joined.as_path() } else { graph.root_path(what) };
            return via_rust_analyzer(&root, path, symbol);
        }
        return print_dependents(&graph, what);
    }
    println!("{}", summary(&graph));
    // A cycle is the one line in this output that is a defect rather than a
    // measurement, so it is the exit code. It used to be a gate's verdict, in a
    // mode that compared a generated page; the page is gone with the `docs/` folder.
    if crate_cycle(&graph).is_some() { 1 } else { 0 }
}

// --------------------------------------------------------------------- model

/// How sure the graph is of one edge.
///
/// `Extracted` is read off an explicit `use` or `mod` line. `Inferred` is a
/// path the rule completed: a short path naming a sibling module, or a path
/// that starts with another crate's name. `Ambiguous` is a short path that
/// matched a module at more than one scope, where the choice was a guess.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Confidence {
    Extracted,
    Inferred,
    Ambiguous,
}

impl Confidence {
    fn as_str(self) -> &'static str {
        match self {
            Confidence::Extracted => "EXTRACTED",
            Confidence::Inferred => "INFERRED",
            Confidence::Ambiguous => "AMBIGUOUS",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Kind {
    Normal,
    Build,
    Dev,
}

impl Kind {
    fn as_str(self) -> &'static str {
        match self {
            Kind::Normal => "normal",
            Kind::Build => "build",
            Kind::Dev => "dev",
        }
    }
}

pub struct Graph {
    /// Workspace package names, sorted.
    pub crates: Vec<String>,
    /// (from, to, kind), sorted, workspace members only.
    pub crate_edges: Vec<(String, String, Kind)>,
    /// `crate::a::b` module paths per crate.
    pub modules: BTreeMap<String, BTreeSet<String>>,
    /// The file a module lives in, and the crate it belongs to, so
    /// `--dependents` can be given a path. Keyed by file because module paths
    /// repeat across crates: every crate has a `crate` module.
    pub file_owner: BTreeMap<PathBuf, (String, String)>,
    /// (from module path, to module path), within one crate: both the `mod`
    /// declarations and the `use` paths.
    pub module_edges: BTreeSet<(String, String)>,
    /// Path expressions written in the code itself (`crate::a::f(..)`,
    /// `super::b::g(..)`), which are dependencies with no `use` line behind
    /// them. A separate kind: mixing them into `use` edges hides which line in
    /// the file a reader should go and look at.
    pub path_edges: BTreeSet<(String, String)>,
    /// Modules whose file has a glob import. A glob brings names in with no edge
    /// written, so every count that passes through one is a lower bound.
    pub glob_modules: BTreeSet<String>,
    /// How sure each module edge is, by (from, to).
    pub confidence: BTreeMap<(String, String), Confidence>,
    /// Path expressions that named a local module and did not resolve.
    pub unresolved_paths: Vec<(String, String, String)>,
    /// The `use` edges alone. A `mod` line makes a module hold another, which
    /// makes every sibling of a child look like its dependent; a `use` line is
    /// one module naming another, which is what "what breaks if I change this"
    /// asks about.
    pub use_edges: BTreeSet<(String, String)>,
    /// `use` lines that named a local path and did not resolve to a module.
    pub unresolved: Vec<(String, String, String)>,
    /// Glob imports, counted because the graph cannot follow them.
    pub globs: usize,
    /// Items the module scan could not place, by reason.
    pub blind: BTreeMap<&'static str, usize>,
}

/// One crate's modules: its name and the (module path, file) pairs the walk
/// found. The module paths themselves live in `Graph::modules`, keyed by crate,
/// so this is the file list and not a second copy of the set.
type CrateModules = (String, Vec<(String, PathBuf)>);

fn metadata(root: &Path) -> Result<crate::json::Json, String> {
    let out = std::process::Command::new("cargo")
        .args(["metadata", "--format-version", "1", "--no-deps"])
        .current_dir(root)
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "cargo metadata exited {}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr).lines().next().unwrap_or("")
        ));
    }
    crate::json::parse(&String::from_utf8_lossy(&out.stdout))
}

pub fn build(root: &Path) -> Result<Graph, String> {
    let meta = metadata(root)?;
    let packages = meta.get("packages").and_then(|p| p.as_arr()).unwrap_or(&[]);
    let mut crates: Vec<String> = Vec::new();
    let mut dirs: BTreeMap<String, PathBuf> = BTreeMap::new();
    for p in packages {
        let Some(name) = p.get("name").and_then(|n| n.as_str()) else { continue };
        let Some(dir) = p.get("manifest_path").and_then(|m| m.as_str()) else { continue };
        // copy at the boundary: the graph owns the crate list and the dir map
        crates.push(String::from(name));
        dirs.insert(String::from(name), PathBuf::from(dir).parent().unwrap_or(Path::new(".")).to_path_buf());
    }
    crates.sort();
    crates.dedup();

    let mut crate_edges: Vec<(String, String, Kind)> = Vec::new();
    for p in packages {
        let Some(from) = p.get("name").and_then(|n| n.as_str()) else { continue };
        for d in p.get("dependencies").and_then(|d| d.as_arr()).unwrap_or(&[]) {
            let Some(to) = d.get("name").and_then(|n| n.as_str()) else { continue };
            if !crates.iter().any(|c| c == to) {
                continue;
            }
            let kind = match d.get("kind").and_then(|k| k.as_str()) {
                Some("build") => Kind::Build,
                Some("dev") => Kind::Dev,
                _ => Kind::Normal,
            };
            crate_edges.push((String::from(from), String::from(to), kind));
        }
    }
    crate_edges.sort();
    crate_edges.dedup();

    let mut modules: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut file_owner: BTreeMap<PathBuf, (String, String)> = BTreeMap::new();
    let mut module_edges: BTreeSet<(String, String)> = BTreeSet::new();
    let mut use_edges: BTreeSet<(String, String)> = BTreeSet::new();
    let mut path_edges: BTreeSet<(String, String)> = BTreeSet::new();
    let mut glob_modules: BTreeSet<String> = BTreeSet::new();
    let mut unresolved_paths: Vec<(String, String, String)> = Vec::new();
    let mut confidence: BTreeMap<(String, String), Confidence> = BTreeMap::new();
    let mut unresolved: Vec<(String, String, String)> = Vec::new();
    let mut globs = 0usize;
    let mut blind: BTreeMap<&'static str, usize> = BTreeMap::new();

    // Pass one: the modules of every crate, so that a path naming another
    // crate can be resolved into that crate's modules in pass two.
    //
    // One crate's name, its module paths, and the (module, file) pairs it was
    // found in. A named tuple rather than three locals per crate, because the
    // two passes are separated by the whole tree and the three travel together.
    let mut per_crate: Vec<CrateModules> = Vec::new();
    for krate in &crates {
        let Some(dir) = dirs.get(krate) else { continue };
        let mut found: BTreeSet<String> = BTreeSet::new();
        let mut files: Vec<(String, PathBuf)> = Vec::new();
        let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
        // A `mod` line is a real dependency: the module that declares another
        // holds it, and the compiler will not build one without the other.
        let mut declared: BTreeSet<(String, String)> = BTreeSet::new();
        for root_file in crate_roots(dir) {
            collect_modules(&root_file, "crate", &mut found, &mut files, &mut blind, &mut seen, &mut declared);
        }
        for (parent, child) in &declared {
            let edge = (format!("{krate}::{parent}"), format!("{krate}::{child}"));
            module_edges.insert(edge);
        }
        for (m, f) in &files {
            file_owner.insert(PathBuf::from(f), (String::from(krate.as_str()), String::from(m.as_str())));
        }
        per_crate.push((String::from(krate.as_str()), files));
        modules.insert(String::from(krate.as_str()), found);
    }

    // Pass two: the edges, now that every crate's modules are known.
    for (krate, files) in &per_crate {
        let found = &modules[krate];
        // Every module path is written with its crate in front, because a path
        // can name a module of another crate and one key space is easier to
        // answer questions in than two.
        let q = |m: &str| format!("{krate}::{m}");
        for (module_path, file) in files {
            let text = std::fs::read_to_string(file).unwrap_or_default();
            let masked_file = mask(&text);
            for line in masked_file.lines() {
                let line = line.trim();
                let is_use = line.starts_with("use ") || line.starts_with("pub use ");
                if !is_use {
                    for path in path_expressions(line) {
                        match resolve_path(module_path, &path, found, &crates, &modules, krate) {
                            Resolution::Module(to, c) => {
                                if &to != module_path {
                                    let key = (q(module_path), to);
                                    module_edges.insert((q(module_path), String::from(key.1.as_str())));
                                    path_edges.insert((q(module_path), String::from(key.1.as_str())));
                                    confidence.entry(key).or_insert(c);
                                }
                            }
                            Resolution::External => {}
                            Resolution::Unresolved => {
                                unresolved_paths.push((
                                    String::from(krate.as_str()),
                                    String::from(module_path.as_str()),
                                    path,
                                ))
                            }
                        }
                    }
                    continue;
                }
                for path in use_paths(line) {
                    if path.contains('*') {
                        globs += 1;
                        glob_modules.insert(String::from(module_path.as_str()));
                        continue;
                    }
                    match resolve_path(module_path, &path, found, &crates, &modules, krate) {
                        Resolution::Module(to, c) => {
                            if &to != module_path {
                                let key = (q(module_path), to);
                                module_edges.insert((q(module_path), String::from(key.1.as_str())));
                                use_edges.insert((q(module_path), String::from(key.1.as_str())));
                                confidence.entry(key).or_insert(c);
                            }
                        }
                        Resolution::External => {}
                        Resolution::Unresolved => {
                            unresolved.push((
                                String::from(krate.as_str()),
                                String::from(module_path.as_str()),
                                path.into_owned(),
                            ))
                        }
                    }
                }
            }
        }
    }
    unresolved.sort();
    unresolved.dedup();
    unresolved_paths.sort();
    unresolved_paths.dedup();

    Ok(Graph {
        crates,
        crate_edges,
        modules,
        file_owner,
        module_edges,
        confidence,
        use_edges,
        path_edges,
        glob_modules,
        unresolved_paths,
        unresolved,
        globs,
        blind,
    })
}

fn crate_roots(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for rel in ["src/lib.rs", "src/main.rs"] {
        let p = dir.join(rel);
        if p.is_file() {
            out.push(p);
        }
    }
    // Tests and examples are their own crate roots and they consume the crate:
    // a reference from `tests/harness/src/bin/*.rs` is a dependency the graph
    // did not see at all until it read them.
    for top in ["tests", "examples"] {
        let d = dir.join(top);
        let Ok(rd) = std::fs::read_dir(&d) else { continue };
        let mut extra: Vec<PathBuf> = rd
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.extension().map(|x| x == "rs").unwrap_or(false))
            .collect();
        extra.sort();
        out.extend(extra);
    }
    let bins = dir.join("src/bin");
    if let Ok(rd) = std::fs::read_dir(&bins) {
        let mut extra: Vec<PathBuf> = rd
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.extension().map(|x| x == "rs").unwrap_or(false))
            .collect();
        extra.sort();
        out.extend(extra);
    }
    out
}

/// Follow `mod` declarations from one file, recording every module path and the
/// file that holds it. An inline `mod x { .. }` is a module path with the same
/// file; a `mod x;` resolves to `x.rs` or `x/mod.rs`, or to the target of a
/// `#[path = "..."]` attribute on the line above it.
fn collect_modules(
    file: &Path,
    prefix: &str,
    found: &mut BTreeSet<String>,
    files: &mut Vec<(String, PathBuf)>,
    blind: &mut BTreeMap<&'static str, usize>,
    seen: &mut BTreeSet<PathBuf>,
    edges: &mut BTreeSet<(String, String)>,
) {
    // A `mod` line that points back at a file already read is a cycle in the
    // declarations (two `#[path]` attributes onto one file, or a module that
    // declares its own parent). Following it again is an infinite walk.
    if !seen.insert(file.to_path_buf()) {
        return;
    }
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(_) => {
            *blind.entry("a declared file that could not be read").or_default() += 1;
            return;
        }
    };
    found.insert(String::from(prefix));
    // By file, not by module path: every bin, test and example of a crate is its
    // own root and they all start at `crate`, so keying on the path kept one of
    // them and dropped the rest from `file_owner`.
    if !files.iter().any(|(_, f)| f == file) {
        files.push((String::from(prefix), file.to_path_buf()));
    }
    let masked = mask(&text);
    let dir = file.parent().unwrap_or(Path::new("."));
    let mut pending_path: Option<&str> = None;
    let mut depth_at_inline: Vec<usize> = Vec::new();
    let mut depth = 0usize;
    for raw in masked.lines() {
        let line = raw.trim();
        if line.starts_with("#[path")
            && let Some(p) = line.split('"').nth(1)
        {
            pending_path = Some(p);
        }
        let mod_line = {
            let mut l = line;
            for vis in ["pub(crate) ", "pub(super) ", "pub(self) ", "pub ", "unsafe "] {
                if let Some(rest) = l.strip_prefix(vis) {
                    l = rest;
                    break;
                }
            }
            l.strip_prefix("mod ")
        };
        if let Some(rest) = mod_line {
            let name: String = rest
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            if name.is_empty() {
                continue;
            }
            let child = format!("{prefix}::{name}");
            if rest.starts_with(&format!("{name};")) {
                let target = match pending_path.take() {
                    Some(p) => {
                        *blind.entry("a `#[path]` module").or_default() += 1;
                        dir.join(p)
                    }
                    None => {
                        let a = dir.join(format!("{name}.rs"));
                        if a.is_file() {
                            a
                        } else {
                            dir.join(&name).join("mod.rs")
                        }
                    }
                };
                if target.is_file() {
                    collect_modules(&target, &child, found, files, blind, seen, edges);
                    edges.insert((String::from(prefix), child));
                } else {
                    *blind.entry("a `mod` with no file behind it").or_default() += 1;
                    found.insert(child);
                }
            } else {
                depth_at_inline.push(depth);
                edges.insert((String::from(prefix), String::from(child.as_str())));
                found.insert(child);
            }
        }
        depth += raw.bytes().filter(|b| *b == b'{').count();
        depth = depth.saturating_sub(raw.bytes().filter(|b| *b == b'}').count());
        while let Some(d) = depth_at_inline.last() {
            if *d > depth {
                depth_at_inline.pop();
            } else {
                break;
            }
        }
    }
}


/// The paths a `use` line names, one per item in a braced list.
fn use_paths(line: &str) -> Vec<Cow<'_, str>> {
    let mut body = line.trim();
    for p in ["pub use ", "use "] {
        if let Some(rest) = body.strip_prefix(p) {
            body = rest;
            break;
        }
    }
    let body = body.trim().trim_end_matches(';').trim();
    let mut out = Vec::new();
    match (body.find('{'), body.rfind('}')) {
        (Some(open), Some(close)) if close > open => {
            let head = body[..open].trim_end_matches("::").trim();
            for item in body[open + 1..close].split(',') {
                let item = item.trim();
                if item.is_empty() {
                    continue;
                }
                if head.is_empty() {
                    out.push(Cow::Borrowed(item));
                } else {
                    out.push(Cow::Owned(format!("{head}::{item}")));
                }
            }
        }
        _ => out.push(Cow::Borrowed(body)),
    }
    out.retain(|p| !p.is_empty());
    out
}

pub enum Resolution {
    Module(String, Confidence),
    External,
    Unresolved,
}

/// Resolve one `use` path from a module to a module path in the same crate.
fn resolve_path(
    from: &str,
    path: &str,
    modules: &BTreeSet<String>,
    crates: &[String],
    all: &BTreeMap<String, BTreeSet<String>>,
    krate: &str,
) -> Resolution {
    let segs: Vec<&str> = path.split("::").map(|s| s.trim()).filter(|s| !s.is_empty()).collect();
    // An explicit prefix names its scope; anything the rule had to complete is
    // a reading, not a transcription.
    let mut confidence = Confidence::Extracted;
    if segs.is_empty() {
        return Resolution::External;
    }
    let mut base: Vec<&str> = from.split("::").collect();
    let mut rest: &[&str] = &segs;
    match segs[0] {
        "crate" => {
            base = vec!["crate"];
            rest = &segs[1..];
        }
        "self" => rest = &segs[1..],
        "super" => {
            while rest.first() == Some(&"super") {
                if base.len() > 1 {
                    base.pop();
                }
                rest = &rest[1..];
            }
        }
        first => {
            let as_crate = first.replace('-', "_");
            // A path that starts with another crate's name is a dependency on a
            // module inside that crate: `rutrix_formats::pdf::Obj` is the `pdf`
            // module of rutrix-formats. Stopping at the crate threw away the
            // edge that says which module is used, which is the whole question.
            if let Some(other) = crates.iter().find(|c| c.replace('-', "_") == as_crate) {
                let Some(mods) = all.get(other) else { return Resolution::External };
                let mut candidate: Vec<&str> = vec!["crate"];
                for seg in &segs[1..] {
                    candidate.push(*seg);
                }
                while !candidate.is_empty() {
                    let joined = candidate.join("::");
                    if mods.contains(&joined) {
                        return Resolution::Module(
                            format!("{other}::{joined}"),
                            Confidence::Inferred,
                        );
                    }
                    candidate.pop();
                }
                // The crate is named but no module of it is: the crate edge is
                // already in the crate graph, so this is not a lost edge.
                return Resolution::External;
            }
            // A path whose first segment starts lowercase and is not a crate is
            // a module named relative to this one. The language only allows
            // that for a child of the current module, or from the crate root
            // for a root module, but a call written `tables::x(..)` inside
            // `crate::pdf` means `crate::pdf::tables`, and a call written
            // `matrix::targets(..)` inside the crate root means `crate::matrix`.
            // Try the current module, then each ancestor, then the crate root.
            let starts_lower = first.chars().next().map(|c| c.is_ascii_lowercase()).unwrap_or(false);
            if !starts_lower {
                return Resolution::External;
            }
            // Every scope that could hold this name is a candidate. One is a
            // rule; more than one is a guess and the edge says so.
            // Counted, not collected: only the widest scope is used, and the
            // count is what tells a rule from a guess.
            let mut scopes: Vec<&str> = from.split("::").collect();
            let mut hits = 0usize;
            let mut widest: Option<usize> = None;
            while !scopes.is_empty() {
                let mut probe = scopes.join("::");
                probe.push_str("::");
                probe.push_str(first);
                if modules.contains(&probe) {
                    hits += 1;
                    if widest.is_none() {
                        widest = Some(scopes.len());
                    }
                }
                scopes.pop();
            }
            match hits {
                0 => return Resolution::External,
                1 => {
                    base.truncate(widest.unwrap_or(0));
                    confidence = Confidence::Inferred;
                }
                _ => {
                    base.truncate(widest.unwrap_or(0));
                    confidence = Confidence::Ambiguous;
                }
            }
        }
    }
    // The one place the base is needed as text after it has been consumed.
    let base_joined = if rest.is_empty() { base.join("::") } else { String::new() };
    let base_len = base.len();
    let mut candidate = base;
    for seg in rest {
        candidate.push(*seg);
    }
    // The longest prefix that is a module path wins: an item inside a module
    // resolves to the module that holds it.
    while candidate.len() >= base_len {
        let joined = candidate.join("::");
        if modules.contains(&joined) {
            return Resolution::Module(format!("{krate}::{joined}"), confidence);
        }
        if candidate.len() == 1 {
            break;
        }
        candidate.pop();
    }
    if rest.is_empty() {
        Resolution::Module(format!("{krate}::{base_joined}"), confidence)
    } else {
        Resolution::Unresolved
    }
}

// ------------------------------------------------------------------ reports

fn crate_cycle(g: &Graph) -> Option<Vec<&str>> {
    fn dfs<'a>(
        node: &'a str,
        edges: &BTreeMap<&'a str, Vec<&'a str>>,
        state: &mut BTreeMap<&'a str, u8>,
        stack: &mut Vec<&'a str>,
    ) -> Option<Vec<&'a str>> {
        match state.get(node).copied().unwrap_or(0) {
            1 => {
                let mut cycle: Vec<&str> = Vec::with_capacity(stack.len() + 1);
                cycle.extend_from_slice(stack);
                cycle.push(node);
                return Some(cycle);
            }
            2 => return None,
            _ => {}
        }
        state.insert(node, 1);
        stack.push(node);
        if let Some(next) = edges.get(node) {
            for n in next {
                if let Some(c) = dfs(n, edges, state, stack) {
                    return Some(c);
                }
            }
        }
        stack.pop();
        state.insert(node, 2);
        None
    }
    let mut edges: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (a, b, k) in &g.crate_edges {
        if *k == Kind::Dev {
            continue;
        }
        edges.entry(a.as_str()).or_default().push(b.as_str());
    }
    let mut state = BTreeMap::new();
    for c in &g.crates {
        if let Some(cycle) = dfs(c, &edges, &mut state, &mut Vec::new()) {
            return Some(cycle);
        }
    }
    None
}

fn summary(g: &Graph) -> String {
    let mut s = String::new();
    s.push_str(&format!("crates: {} nodes\n", g.crates.len()));
    for k in [Kind::Normal, Kind::Build, Kind::Dev] {
        let n = g.crate_edges.iter().filter(|(_, _, kk)| *kk == k).count();
        s.push_str(&format!("crate edges ({}): {}\n", k.as_str(), n));
    }
    let modules: usize = g.modules.values().map(|m| m.len()).sum();
    let declares = g.module_edges.len() - g.use_edges.len();
    s.push_str(&format!(
        "modules: {modules} nodes, {declares} `mod` edges, {} `use` edges\n",
        g.use_edges.len()
    ));
    s.push_str(&format!("module edges (path expressions): {}\n", g.path_edges.len()));
    for c in [Confidence::Extracted, Confidence::Inferred, Confidence::Ambiguous] {
        let n = g.confidence.values().filter(|x| **x == c).count();
        s.push_str(&format!("edges {}: {n}\n", c.as_str()));
    }
    s.push_str(&format!(
        "glob imports (not followed): {} in {} modules\n",
        g.globs,
        g.glob_modules.len()
    ));
    s.push_str(&format!("unresolved path expressions: {}\n", g.unresolved_paths.len()));
    s.push_str(&format!("unresolved `use` paths: {}\n", g.unresolved.len()));
    for (what, n) in &g.blind {
        s.push_str(&format!("invisible to this scan: {what}: {n}\n"));
    }
    if let Some(cycle) = crate_cycle(g) {
        s.push_str(&format!("cycle in the crate graph: {}\n", cycle.join(" -> ")));
    }
    let mut ranked: Vec<(&str, usize)> = g
        .crates
        .iter()
        .map(|c| {
            let (direct, indirect) = dependents_of(g, c, None);
            (c.as_str(), direct.len() + indirect.len())
        })
        .collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    s.push_str("crates by dependents (direct + indirect):\n");
    for (c, n) in ranked.iter().take(5) {
        s.push_str(&format!("  {c}: {n}\n"));
    }
    s
}

fn dependents_of<'a>(
    g: &'a Graph,
    target: &str,
    within: Option<&BTreeSet<String>>,
) -> (BTreeSet<&'a str>, BTreeSet<&'a str>) {
    let mut direct: BTreeSet<&str> = BTreeSet::new();
    let mut reverse: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (a, b, _) in &g.crate_edges {
        reverse.entry(b.as_str()).or_default().push(a.as_str());
    }
    // Both kinds are real dependencies: a `use` line and a path expression
    // written in the code. The `mod` star is left out on purpose.
    // Module paths repeat across crates (every crate has a `crate` module), so
    // a module query is answered inside the crate the file belongs to.
    let inside = |m: &str| within.map(|w| w.contains(m)).unwrap_or(true);
    for (a, b) in g.use_edges.iter().chain(g.path_edges.iter()) {
        if !(inside(a) && inside(b)) {
            continue;
        }
        reverse.entry(b.as_str()).or_default().push(a.as_str());
    }
    let name = target_module(g, target);
    for (to, froms) in &reverse {
        if *to == target || to.ends_with(name.as_str()) || *to == name.as_str() {
            for f in froms {
                direct.insert(*f);
            }
        }
    }
    let mut indirect: BTreeSet<&str> = BTreeSet::new();
    let mut frontier: Vec<&str> = direct.iter().copied().collect();
    while let Some(n) = frontier.pop() {
        // The crate root holds every module, so walking on through it would
        // make every sibling an indirect dependent of every other one.
        if n == "crate" {
            continue;
        }
        let Some(froms) = reverse.get(n) else { continue };
        for from in froms {
            if !direct.contains(*from) && indirect.insert(*from) {
                frontier.push(*from);
            }
        }
    }
    (direct, indirect)
}

/// The module path a `--dependents` argument names: a module path as written,
/// or a file path that resolves to the module held in that file.
impl Graph {
    /// The file a `--dependents` argument names, when it names one.
    fn root_path<'a>(&'a self, target: &'a str) -> &'a Path {
        self.file_owner
            .keys()
            .find(|f| f.to_string_lossy().ends_with(target))
            .map(|f| f.as_path())
            .unwrap_or(Path::new(target))
    }
}

fn target_module(g: &Graph, target: &str) -> String {
    if target.ends_with(".rs")
        && let Some((_, (k, m))) = g
            .file_owner
            .iter()
            .find(|(f, _)| f.to_string_lossy().ends_with(target))
    {
        // Qualified, because a cross-crate edge names the crate too.
        return format!("{k}::{m}");
    }
    target.replace('/', "::")
}

/// The crate a `--dependents` argument belongs to, when it names a file.
fn target_crate<'a>(g: &'a Graph, target: &str) -> Option<&'a str> {
    if !target.ends_with(".rs") {
        return None;
    }
    g.file_owner
        .iter()
        .find(|(f, _)| f.to_string_lossy().ends_with(target))
        .map(|(_, (k, _))| k.as_str())
}

fn print_dependents(g: &Graph, target: &str) -> i32 {
    let resolved = target_module(g, target);
    let owning: Vec<&str> = target_crate(g, target).into_iter().collect();
    let within: Option<BTreeSet<String>> = owning
        .first()
        .and_then(|k| g.modules.get(*k))
        .map(|set| set.iter().map(|m| format!("{}::{m}", owning[0])).collect());
    let (mut direct, mut indirect) = dependents_of(g, target, within.as_ref());
    // A module query is also a question about its crate: something that
    // depends on the crate depends on everything in it. Without this,
    // `--dependents crates/rutrix-kinds/src/lib.rs` answered "nothing" while
    // xtask depends on that crate.
    for krate in &owning {
        for (from, to, _) in &g.crate_edges {
            if to.as_str() == *krate && !direct.contains(from.as_str()) {
                direct.insert(from.as_str());
            }
        }
    }
    let declared_by: Vec<&str> = g
        .module_edges
        .iter()
        .filter(|(parent, child)| *child == resolved && within.as_ref().map(|w| w.contains(parent)).unwrap_or(true))
        .map(|(parent, _)| parent.as_str())
        .collect();
    for d in &declared_by {
        indirect.remove(*d);
    }
    if direct.is_empty() && indirect.is_empty() && declared_by.is_empty() {
        println!("graph: nothing depends on `{target}`");
        return 0;
    }
    // A chain that passes through a glob or an unresolved path is a lower
    // bound, and saying so is the difference between a number and a claim.
    let mut reasons: Vec<String> = Vec::new();
    let touched = |m: &str| direct.contains(m) || indirect.contains(m) || m == resolved;
    let globs_in_chain = g.glob_modules.iter().filter(|m| touched(m.as_str())).count();
    if globs_in_chain > 0 {
        reasons.push(format!(
            "{globs_in_chain} module(s) in this chain import a glob (`use a::*`), which brings names in with no edge written"
        ));
    }
    let unresolved_in_chain = g
        .unresolved_paths
        .iter()
        .filter(|(_, from, _)| touched(from.as_str()))
        .count();
    if unresolved_in_chain > 0 {
        reasons.push(format!(
            "{unresolved_in_chain} path expression(s) in this chain did not resolve to a module"
        ));
    }
    let unresolved_use = g.unresolved.iter().filter(|(_, from, _)| touched(from.as_str())).count();
    if unresolved_use > 0 {
        reasons.push(format!("{unresolved_use} `use` path(s) in this chain did not resolve"));
    }
    println!("graph: dependents of `{target}`");
    if !declared_by.is_empty() {
        println!("declared by ({}):", declared_by.len());
        for d in &declared_by {
            println!("  {d}");
        }
    }
    // One borrowed view of the confidence map, so a lookup is a comparison and
    // not a pair of fresh strings for every name printed.
    let by_pair: BTreeMap<(&str, &str), Confidence> = g
        .confidence
        .iter()
        .map(|((from, to), c)| ((from.as_str(), to.as_str()), *c))
        .collect();
    let tag = |m: &str| {
        by_pair
            .get(&(resolved.as_str(), m))
            .or_else(|| by_pair.iter().find(|((_, to), _)| *to == m).map(|(_, c)| c))
            .map(|c| c.as_str())
            .unwrap_or("INFERRED")
    };
    let mut counts: BTreeMap<&'static str, usize> = BTreeMap::new();
    for d in &direct {
        *counts.entry(tag(d)).or_default() += 1;
    }
    let split: Vec<String> = ["EXTRACTED", "INFERRED", "AMBIGUOUS"]
        .iter()
        .filter_map(|k| counts.get(k).map(|n| format!("{n} {k}")))
        .collect();
    println!(
        "direct ({}: {}):",
        direct.len(),
        {
            let text: Cow<str> = if split.is_empty() {
                Cow::Borrowed("none")
            } else {
                Cow::Owned(split.join(", "))
            };
            text
        }
    );
    for d in &direct {
        println!("  {d}  [{}]", tag(d));
    }
    println!("indirect ({}):", indirect.len());
    for d in &indirect {
        println!("  {d}");
    }
    println!(
        "level: modules and crates, not items. A crate-level dependent is named, not counted by \
         its files, so a count of files is lower than the truth"
    );
    if reasons.is_empty() {
        println!("complete: no glob and no unresolved path anywhere in this chain");
    } else {
        println!("NOT COMPLETE: this list is a lower bound.");
        for r in &reasons {
            println!("  - {r}");
        }
    }
    0
}

/// The `crate::`, `super::` and `self::` path expressions on a line of code, as
/// opposed to a `use` line. `super::` is taken from the `use`-less form only:
/// the same text in a `use` line is a `use` edge, and counting it twice would
/// double the dependency.
fn path_expressions(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        // The source is UTF-8 and a path expression only ever starts on an
        // ASCII byte; a mid-character index would panic on the slice below.
        if !line.is_char_boundary(i) {
            i += 1;
            continue;
        }
        let at_word_start = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
        if !at_word_start {
            i += 1;
            continue;
        }
        let rest = &line[i..];
        // Any identifier that opens a `::` path: `crate::a::f`, `super::b::g`,
        // and the bare `matrix::targets(..)` a crate-root module is named with.
        // Which of them is local is `resolve`'s question, not this one's.
        let head_len = rest
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .count();
        let head = &rest[..head_len];
        if head.is_empty() || !rest[head_len..].starts_with("::") {
            i += 1;
            continue;
        }
        let mut path = String::new();
        let mut j = i;
        let mut segment_start = true;
        while j < bytes.len() {
            let c = bytes[j] as char;
            if c.is_ascii_alphanumeric() || c == '_' {
                path.push(c);
                segment_start = false;
                j += 1;
            } else if c == ':' && j + 1 < bytes.len() && bytes[j + 1] == b':' {
                path.push_str("::");
                segment_start = true;
                j += 2;
            } else {
                break;
            }
        }
        if !segment_start && path.contains("::") {
            out.push(path);
        }
        i = j.max(i + head.len());
    }
    out
}

// ------------------------------------------------- rust-analyzer, when present

/// Drive rust-analyzer's LSP to answer one question the text graph cannot:
/// which files reference this item. It is a reference, not a foundation: the
/// binary is not in the toolchain by default, the workspace takes about half a
/// minute to load, and it answers at item level where the graph answers at
/// module level.
fn via_rust_analyzer(root: &Path, file: &Path, symbol: Option<&str>) -> i32 {
    let source = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("xtask graph: cannot read {}: {e}", file.display());
            return 2;
        }
    };
    let (name, line, col) = match symbol {
        Some(want) => {
            // The definition line first: the name is also written on every use
            // line in the file, and asking about a use line asks about the
            // wrong thing.
            let mut found = None;
            for (i, l) in source.lines().enumerate() {
                let t = l.trim_start();
                for head in ["pub fn ", "pub struct ", "pub enum ", "fn ", "struct ", "enum "] {
                    if let Some(rest) = t.strip_prefix(head) {
                        if rest.starts_with(want) {
                            let col = l.find(want).unwrap_or(0);
                            found = Some((want, i + 1, col));
                        }
                        break;
                    }
                }
                if found.is_some() {
                    break;
                }
            }
            if found.is_none() {
                for (i, l) in source.lines().enumerate() {
                    if let Some(at) = l.find(want) {
                        found = Some((want, i + 1, at));
                        break;
                    }
                }
            }
            match found {
                Some(f) => f,
                None => {
                    eprintln!("xtask graph: `{want}` is not written in {}", file.display());
                    return 2;
                }
            }
        }
        None => {
            let mut found = None;
            for (i, l) in source.lines().enumerate() {
                let t = l.trim_start();
                for head in ["pub fn ", "pub struct ", "pub enum "] {
                    if let Some(rest) = t.strip_prefix(head) {
                        let end = rest
                            .find(|c: char| !(c.is_alphanumeric() || c == '_'))
                            .unwrap_or(rest.len());
                        let n = &rest[..end];
                        if !n.is_empty() {
                            let col = l.find(n).unwrap_or(0);
                            found = Some((n, i + 1, col));
                        }
                        break;
                    }
                }
                if found.is_some() {
                    break;
                }
            }
            match found {
                Some(f) => f,
                None => {
                    eprintln!(
                        "xtask graph: no public item to ask about in {}; pass --symbol NAME",
                        file.display()
                    );
                    return 2;
                }
            }
        }
    };

    let mut child = match std::process::Command::new("rust-analyzer")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .current_dir(root)
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            eprintln!("xtask graph: no rust-analyzer to ask ({e}); the text graph is the answer here");
            return 2;
        }
    };
    use std::io::Write as _;
    let mut stdin = child.stdin.take().expect("piped");
    let mut stdout = child.stdout.take().expect("piped");
    let mut next_id = 1u64;

    let mut send = |method: &str, params: &str, id: Option<u64>| {
        let mut msg = format!("{{\"jsonrpc\":\"2.0\",\"method\":{method:?},\"params\":");
        msg.push_str(params);
        if let Some(id) = id {
            msg.push_str(&format!(",\"id\":{id}"));
        }
        msg.push('}');
        let _ = stdin.write_all(format!("Content-Length: {}\r\n\r\n", msg.len()).as_bytes());
        let _ = stdin.write_all(msg.as_bytes());
        let _ = stdin.flush();
    };

    let root_uri = format!("file://{}", root.display());
    send(
        "initialize",
        &render(&obj(vec![
            ("processId", crate::json::Json::Num(std::process::id() as f64)),
            ("rootUri", crate::json::Json::Str(root_uri)),
            ("capabilities", obj(vec![])),
        ])),
        Some(next_id),
    );
    next_id += 1;
    send("initialized", &render(&obj(vec![])), None);

    // The initialize reply arrives before the workspace is loaded, and a
    // reference request answered then returns nothing at all. A symbol query
    // that comes back with results is the readiness probe; on this tree the
    // load takes about 36 seconds.
    let mut ready = false;
    for _ in 0..40 {
        let pid = next_id;
        next_id += 1;
        send(
            "workspace/symbol",
            &render(&obj(vec![("query", crate::json::Json::Str(String::from("targets")))])),
            Some(pid),
        );
        match wait_response(&mut stdout, pid) {
            Some(m) => {
                let got = m.get("result").and_then(|r| r.as_arr()).map(|a| !a.is_empty()).unwrap_or(false);
                if got {
                    ready = true;
                    break;
                }
            }
            None => break,
        }
        std::thread::sleep(std::time::Duration::from_millis(800));
    }
    if !ready {
        eprintln!("xtask graph: rust-analyzer did not finish loading the workspace; nothing was asked");
        let _ = child.kill();
        return 2;
    }

    let uri = format!("file://{}", file.display());
    // Rendered once: the first ask and every retry send the same body, and only
    // the id differs.
    let refs = render(&obj(vec![
        (
            "textDocument",
            obj(vec![("uri", crate::json::Json::Str(uri))]),
        ),
        (
            "position",
            obj(vec![
                ("line", crate::json::Json::Num((line - 1) as f64)),
                ("character", crate::json::Json::Num(col as f64)),
            ]),
        ),
        ("context", obj(vec![("includeDeclaration", crate::json::Json::Bool(false))])),
    ]));
    let id = next_id;
    send("textDocument/references", &refs, Some(id));

    // The index can still be filling after the first symbol replies, and an
    // empty reference list then means "not yet", not "nothing". Ask again.
    let mut reply = None;
    for _ in 0..10 {
        let rid = next_id;
        next_id += 1;
        send("textDocument/references", &refs, Some(rid));
        let got = wait_response(&mut stdout, rid);
        let empty = got
            .as_ref()
            .and_then(|m| m.get("result"))
            .and_then(|r| r.as_arr())
            .map(|a| a.is_empty())
            .unwrap_or(true);
        reply = got;
        if !empty {
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(3000));
    }
    let _ = child.kill();
    let Some(reply) = reply else {
        eprintln!("xtask graph: rust-analyzer did not answer the reference request");
        return 2;
    };
    let mut files: BTreeSet<String> = BTreeSet::new();
    let mut sites = 0usize;
    for loc in reply.get("result").and_then(|r| r.as_arr()).unwrap_or(&[]) {
        sites += 1;
        if let Some(u) = loc.get("uri").and_then(|u| u.as_str()) {
            let path = u.trim_start_matches("file://");
            files.insert(
                String::from(path.strip_prefix(&format!("{}/", root.display())).unwrap_or(path)),
            );
        }
    }
    println!("rust-analyzer: {sites} reference(s) to `{name}` in {} file(s)", files.len());
    for f in &files {
        println!("  {f}");
    }
    0
}

fn render(j: &crate::json::Json) -> String {
    use crate::json::Json;
    match j {
        Json::Null => String::from("null"),
        Json::Bool(b) => format!("{b}"),
        Json::Num(n) => format!("{n}"),
        Json::Str(s) => format!("{s:?}"),
        Json::Arr(a) => format!("[{}]", a.iter().map(render).collect::<Vec<_>>().join(",")),
        Json::Obj(m) => format!(
            "{{{}}}",
            m.iter()
                .map(|(k, v)| format!("{k:?}:{}", render(v)))
                .collect::<Vec<_>>()
                .join(",")
        ),
    }
}

fn obj(pairs: Vec<(&str, crate::json::Json)>) -> crate::json::Json {
    crate::json::Json::Obj(pairs.into_iter().map(|(k, v)| (String::from(k), v)).collect())
}

fn read_message(stdout: &mut std::process::ChildStdout) -> Option<crate::json::Json> {
    use std::io::Read;
    let mut header = Vec::new();
    let mut byte = [0u8; 1];
    while !header.ends_with(b"\r\n\r\n") {
        if stdout.read_exact(&mut byte).is_err() {
            return None;
        }
        header.push(byte[0]);
        if header.len() > 4096 {
            return None;
        }
    }
    let text = String::from_utf8_lossy(&header);
    let mut len: Option<usize> = None;
    for l in text.lines() {
        let lower = l.to_ascii_lowercase();
        if let Some(v) = lower.strip_prefix("content-length:") {
            len = v.trim().parse().ok();
            break;
        }
    }
    let len = len?;
    let mut body = vec![0u8; len];
    stdout.read_exact(&mut body).ok()?;
    crate::json::parse(&String::from_utf8_lossy(&body)).ok()
}

fn wait_response(stdout: &mut std::process::ChildStdout, id: u64) -> Option<crate::json::Json> {
    for _ in 0..2000 {
        let m = read_message(stdout)?;
        if m.get("id").and_then(|i| i.as_f64()) == Some(id as f64) {
            return Some(m);
        }
    }
    None
}

// ------------------------------------------------------- callers, over the graph

/// Words that are never a call target, so they never reach the index.
const KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern",
    "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub",
    "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe",
    "use", "where", "while", "union", "yield", "try", "macro", "box",
];

/// One item found in the tree: every visibility, because the caller of a private
/// function is exactly what this is for.
struct Item {
    line: usize,
    kind: &'static str,
    name: String,
    impl_ty: Option<String>,
    module: String,
}

/// One item that can be called or mentioned, with the lines it owns.
struct Def {
    module: String,
    name: String,
    qualified: String,
    kind: &'static str,
    file: PathBuf,
    line: usize,
    end: usize,
    impl_ty: Option<String>,
}

enum Res {
    /// A definition, and whether the bare name alone picked it.
    One(usize, bool),
    /// This many definitions carry the name and nothing narrowed it.
    Many(usize),
    None,
}

struct Index {
    defs: Vec<Def>,
    by_qualified: HashMap<String, Vec<usize>>,
    by_bare: HashMap<String, Vec<usize>>,
    /// callee -> (caller, line)
    rev: HashMap<usize, Vec<(usize, usize)>>,
    /// Per file, the definition spans, so a line can be named by its function.
    spans: HashMap<PathBuf, Vec<(usize, usize, usize)>>,
    sites: usize,
    by_name_only: usize,
    ambiguous: usize,
    /// The same count, restricted to `crates/burhan`: the number a proof gate has
    /// to print beside an answer about proofs. A tree-wide number says nothing
    /// about whether this scan could see the crate the answer is about.
    burhan_ambiguous: usize,
    build_ms: u128,
}

pub(crate) fn callers(args: &[String]) -> i32 {
    let Some(name) = args.iter().find(|a| !a.starts_with("--")).map(|a| a.as_str()) else {
        eprintln!("usage: cargo xtask callers NAME [--depth N] [--root DIR]");
        return 2;
    };
    let root = map::root_of(args);
    let max_depth = depth_of(args);
    let started = Instant::now();
    let (tree, mut src) = map::read_tree(&root);
    if tree.packages.is_empty() {
        eprintln!("xtask callers: no Cargo.toml found under {}", root.display());
        return 2;
    }
    let pkgs = crate_names(&tree);
    let index = Index::build(&tree, &mut src, &pkgs);
    let files = map::tree_files(&tree, &mut src);

    let targets: Vec<usize> = index
        .defs
        .iter()
        .enumerate()
        .filter(|(_, d)| {
            d.name == name || d.qualified == name || d.qualified.ends_with(&format!("::{name}"))
        })
        .map(|(i, _)| i)
        .collect();

    out!(
        "callers: {name}, {} definition{}",
        targets.len(),
        if targets.len() == 1 { "" } else { "s" }
    );
    out!(
        "index: {} items, {} resolved references ({} picked by the bare name alone), {} ambiguous, built in {} ms",
        index.defs.len(),
        index.sites,
        index.by_name_only,
        index.ambiguous,
        index.build_ms
    );
    out!("not followed: calls a macro writes, calls through a generic parameter or a trait object, and anything outside a function or item body");
    out!();

    if targets.is_empty() {
        let mentions = count_mentions(&mut src, &files, name);
        out!("no definition named {name} in the tree; {mentions} lines mention it");
        out!("`cargo xtask find {name}` lists them");
        return 0;
    }

    out!("== defined ==========================================================");
    for &t in &targets {
        let d = &index.defs[t];
        out!("  {}:{}  {} {}", map::rel(&root, &d.file), d.line, d.kind, d.qualified);
    }
    out!();

    // Everything that reaches a target, by depth, following callers backwards.
    let mut depth: HashMap<usize, usize> = HashMap::new();
    let mut queue: Vec<(usize, usize)> = Vec::new();
    for &t in &targets {
        depth.insert(t, 0);
        queue.push((t, 0));
    }
    let mut direct: Vec<(usize, usize)> = Vec::new();
    let mut i = 0;
    while i < queue.len() {
        let (node, d) = queue[i];
        i += 1;
        if max_depth.is_some_and(|m| d >= m) {
            continue;
        }
        if let Some(callers) = index.rev.get(&node) {
            for &(from, line) in callers {
                if d == 0 {
                    direct.push((from, line));
                }
                if let std::collections::hash_map::Entry::Vacant(e) = depth.entry(from) {
                    e.insert(d + 1);
                    queue.push((from, d + 1));
                }
            }
        }
    }
    direct.sort_by(|a, b| {
        (index.defs[a.0].file.as_path(), a.1, a.0).cmp(&(index.defs[b.0].file.as_path(), b.1, b.0))
    });
    direct.dedup();

    out!("== direct callers ({}) ===============================================", direct.len());
    for (from, line) in &direct {
        let d = &index.defs[*from];
        out!("  {}:{}  {}", map::rel(&root, &d.file), line, d.qualified);
    }
    if direct.is_empty() {
        out!("  none: nothing in a function or item body refers to it by a name that resolves");
    }
    out!();

    let mut reach: Vec<(usize, usize)> = depth
        .iter()
        .filter(|(n, d)| **d > 0 && !targets.contains(n))
        .map(|(n, d)| (*n, *d))
        .collect();
    reach.sort_by(|a, b| {
        (a.1, index.defs[a.0].qualified.as_str()).cmp(&(b.1, index.defs[b.0].qualified.as_str()))
    });
    let mut per_module: HashMap<&str, (usize, usize)> = HashMap::new();
    for (n, d) in &reach {
        let e = per_module.entry(index.defs[*n].module.as_str()).or_insert((0, usize::MAX));
        e.0 += 1;
        e.1 = e.1.min(*d);
    }
    let mut modules: Vec<(&str, (usize, usize))> = per_module.into_iter().collect();
    modules.sort_by(|a, b| b.1.0.cmp(&a.1.0).then(a.0.cmp(b.0)));

    let reach_head = match max_depth {
        Some(m) => format!("== reach within depth {m}: {} items in {} modules", reach.len(), modules.len()),
        None => format!("== reach: {} items in {} modules can reach it", reach.len(), modules.len()),
    };
    out!("{reach_head} ==========================================");
    if !reach.is_empty() {
        out!("{:<52} {:>6} {:>7}", "module", "count", "depth");
        for (m, (count, d)) in &modules {
            out!("{m:<52} {count:>6} {d:>7}");
        }
    }
    out!();

    // Every mention of the name the index could not place, with the reason.
    let mut unresolved: Vec<(String, usize, String)> = Vec::new();
    let mut resolved_mentions = 0usize;
    for file in &files {
        let masked = &src.get(file).masked;
        let module = file_module(&tree, file);
        let package = package_of(&tree, &module, file);
        let uses = use_map(masked, &module, &package, &pkgs);
        for (i, line) in masked.split('\n').enumerate() {
            if !map::mentions(line, name) {
                continue;
            }
            let holder = enclosing(&index, file, i + 1);
            let impl_ty = holder.and_then(|d| index.defs[d].impl_ty.as_deref());
            for tok in tokens(line, i + 1) {
                if tok.text != name {
                    continue;
                }
                match resolve_item(&index, &tok, &module, &uses, impl_ty, &pkgs) {
                    Res::One(d, _) if targets.contains(&d) => resolved_mentions += 1,
                    Res::One(d, _) => unresolved.push((
                        map::rel(&root, file),
                        i + 1,
                        format!("resolves to {}", index.defs[d].qualified),
                    )),
                    Res::Many(n) => unresolved.push((
                        map::rel(&root, file),
                        i + 1,
                        format!("ambiguous: {n} definitions named `{name}`"),
                    )),
                    Res::None => unresolved.push((
                        map::rel(&root, file),
                        i + 1,
                        "no definition named this is in scope (a local, a field, a macro, or a name this cannot see)"
                            .into(),
                    )),
                }
            }
        }
    }
    out!(
        "== unresolved mentions of `{name}` ({}) ==============================",
        unresolved.len()
    );
    out!("{resolved_mentions} other mentions resolved to the definitions above");
    for (file, line, why) in &unresolved {
        out!("  {file}:{line}  {why}");
    }
    out!();
    out!("elapsed: {} ms", started.elapsed().as_millis());
    0
}

fn depth_of(args: &[String]) -> Option<usize> {
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--depth"
            && let Some(v) = args.get(i + 1)
        {
            return v.parse().ok();
        }
        i += 1;
    }
    None
}

fn count_mentions(src: &mut Sources, files: &[PathBuf], name: &str) -> usize {
    let mut n = 0;
    for file in files {
        let masked = &src.get(file).masked;
        for line in masked.split('\n') {
            if map::mentions(line, name) {
                n += 1;
            }
        }
    }
    n
}

impl Index {
    fn build(tree: &Tree, src: &mut Sources, pkgs: &HashMap<String, &str>) -> Index {
        let started = Instant::now();
        let files = map::tree_files(tree, src);
        let mut defs: Vec<Def> = Vec::new();
        let mut by_file: HashMap<PathBuf, Vec<usize>> = HashMap::new();
        let mut by_qualified: HashMap<String, Vec<usize>> = HashMap::new();
        let mut by_bare: HashMap<String, Vec<usize>> = HashMap::new();

        for file in &files {
            let masked = &src.get(file).masked;
            let lines: Vec<&str> = masked.split('\n').collect();
            let items = items_in(tree, file, &lines);
            let mut here: Vec<usize> = Vec::new();
            for it in items {
                // `render`, or `Shape::render` for a method.
                let qualified = match &it.impl_ty {
                    Some(ty) => format!("{}::{ty}::{}", it.module, it.name),
                    None => format!("{}::{}", it.module, it.name),
                };
                let idx = defs.len();
                here.push(idx);
                by_qualified.entry(String::from(qualified.as_str())).or_default().push(idx);
                by_bare.entry(String::from(it.name.as_str())).or_default().push(idx);
                defs.push(Def {
                    module: it.module,
                    name: it.name,
                    qualified,
                    kind: it.kind,
                    file: PathBuf::from(file),
                    line: it.line,
                    end: it.line,
                    impl_ty: it.impl_ty,
                });
            }
            by_file.entry(PathBuf::from(file)).or_default().extend(here);
        }

        let mut index = Index {
            defs,
            by_qualified,
            by_bare,
            rev: HashMap::new(),
            spans: HashMap::new(),
            sites: 0,
            by_name_only: 0,
            ambiguous: 0,
            burhan_ambiguous: 0,
            build_ms: 0,
        };

        for file in &files {
            let masked = &src.get(file).masked;
            let lines: Vec<&str> = masked.split('\n').collect();
            let module = file_module(tree, file);
            let package = package_of(tree, &module, file);
            let uses = use_map(masked, &module, &package, pkgs);
            let mine: &[usize] = by_file.get(file).map(|v| v.as_slice()).unwrap_or(&[]);

            for &i in mine {
                if let Some((_, end)) = body_span(&lines, index.defs[i].line) {
                    index.defs[i].end = end;
                    index
                        .spans
                        .entry(PathBuf::from(file))
                        .or_default()
                        .push((index.defs[i].line, end, i));
                }
            }
            if let Some(v) = index.spans.get_mut(file) {
                v.sort();
            }

            for &i in mine {
                let (start, end) = (index.defs[i].line, index.defs[i].end);
                // Resolved against the index as it stands, then applied: the
                // counters and the reverse map are written after the reads, so
                // no name has to be copied out to keep the borrow alive.
                let mut hits: Vec<(usize, bool, usize)> = Vec::new();
                let mut many = 0usize;
                {
                    let impl_ty = index.defs[i].impl_ty.as_deref();
                    let own = index.defs[i].name.as_str();
                    for ln in start..=end.min(lines.len()) {
                        let line = lines[ln - 1];
                        let t = line.trim_start();
                        if t.starts_with("use ") || t.starts_with("pub use ") {
                            continue;
                        }
                        let declared = item_decl(t).map(|(_, n)| n);
                        for tok in tokens(line, ln) {
                            if tok.text == own && tok.qual.is_none() && !tok.dot && ln == start {
                                continue; // the definition naming itself
                            }
                            if tok.qual.is_none() && declared.as_deref() == Some(tok.text) {
                                continue; // a declaration names an item, it does not call it
                            }
                            match resolve_item(&index, &tok, &module, &uses, impl_ty, pkgs) {
                                Res::One(to, by_name) => {
                                    if to != i {
                                        hits.push((to, by_name, ln));
                                    }
                                }
                                Res::Many(_) => many += 1,
                                Res::None => {}
                            }
                        }
                    }
                }
                for (to, by_name, ln) in hits {
                    index.sites += 1;
                    if by_name {
                        index.by_name_only += 1;
                    }
                    index.rev.entry(to).or_default().push((i, ln));
                }
                if many > 0 {
                    index.ambiguous += many;
                    if file.to_string_lossy().contains("crates/burhan/") {
                        index.burhan_ambiguous += many;
                    }
                }
            }
        }
        index.build_ms = started.elapsed().as_millis();
        index
    }
}

fn enclosing(index: &Index, file: &Path, line: usize) -> Option<usize> {
    let spans = index.spans.get(file)?;
    let mut best: Option<(usize, usize)> = None;
    for (start, end, def) in spans {
        if *start <= line && line <= *end {
            let span = end - start;
            if best.is_none_or(|(s, _)| span <= s) {
                best = Some((span, *def));
            }
        }
    }
    best.map(|(_, d)| d)
}

fn file_module<'a>(tree: &'a Tree, file: &Path) -> Cow<'a, str> {
    let (module, _) = map::module_at(tree, file, 1);
    if !module.is_empty() {
        return Cow::Borrowed(module);
    }
    tree.by_file
        .get(file)
        .and_then(|v| v.iter().max_by_key(|(s, e, _, _)| e - s).map(|(_, _, p, _)| p.as_str()))
        .map(Cow::Borrowed)
        .unwrap_or(Cow::Borrowed(""))
}

fn package_of<'a>(tree: &'a Tree, module: &str, file: &Path) -> Cow<'a, str> {
    if let Some((first, _)) = module.split_once("::") {
        return Cow::Owned(String::from(first));
    }
    for p in &tree.packages {
        if file.starts_with(&p.dir) {
            return Cow::Borrowed(p.name.as_str());
        }
    }
    Cow::Borrowed("")
}

fn crate_names(tree: &Tree) -> HashMap<String, &str> {
    tree.packages.iter().map(|p| (p.name.replace('-', "_"), p.name.as_str())).collect()
}

// ------------------------------------------------------------------- items

/// Every `fn`, `struct`, `enum`, `trait`, `union`, `type`, `const` and `static`
/// in a file, with the `impl` block a method sits in. Unlike the map's symbol
/// listing this keeps private items, because the caller of a private function is
/// most of what the question is about.
fn items_in(tree: &Tree, file: &Path, lines: &[&str]) -> Vec<Item> {
    let mut out = Vec::new();
    let mut depth: i32 = 0;
    let mut impls: Vec<(i32, String)> = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let mut opens = 0i32;
        let mut closes = 0i32;
        for b in line.bytes() {
            if b == b'{' {
                opens += 1;
            } else if b == b'}' {
                closes += 1;
            }
        }
        let t = line.trim_start();
        if t.starts_with("impl")
            && matches!(t.as_bytes().get(4), None | Some(b' ') | Some(b'<') | Some(b'!'))
            && opens > closes
            && let Some(ty) = impl_target(t)
        {
            // copy at the boundary: the impl stack outlives the line it was read from
            impls.push((depth + 1, String::from(ty)));
        }
        if let Some((kind, name)) = item_decl(t) {
            let impl_ty = match (kind, impls.last()) {
                ("fn", Some((_, ty))) => Some(String::from(ty.as_str())),
                _ => None,
            };
            let module = map::module_at(tree, file, i + 1).0;
            // copy at the boundary: the item outlives the file text
            let module = if module.is_empty() { map::rel(&tree.root, file) } else { String::from(module) };
            out.push(Item { line: i + 1, kind, name, impl_ty, module });
        }
        depth += opens - closes;
        while impls.last().is_some_and(|(d, _)| *d > depth) {
            impls.pop();
        }
    }
    out
}

/// The item a line declares, after attributes, visibility and modifiers.
fn item_decl(line: &str) -> Option<(&'static str, String)> {
    let mut t = line.trim_start();
    if t.starts_with('#') || t.starts_with("//") {
        return None;
    }
    if let Some(rest) = t.strip_prefix("pub") {
        t = rest.trim_start();
        if t.starts_with('(') {
            let close = t.find(')')?;
            t = t[close + 1..].trim_start();
        }
    }
    loop {
        let mut moved = false;
        for m in ["async ", "unsafe ", "default "] {
            if let Some(rest) = t.strip_prefix(m) {
                t = rest.trim_start();
                moved = true;
            }
        }
        if let Some(rest) = t.strip_prefix("extern ") {
            let rest = rest.trim_start();
            t = match rest.strip_prefix('"') {
                Some(r) => {
                    let q = r.find('"')?;
                    r[q + 1..].trim_start()
                },
                None => rest,
            };
            moved = true;
        }
        if let Some(rest) = t.strip_prefix("const ")
            && rest.trim_start().starts_with("fn ")
        {
            t = rest.trim_start();
            moved = true;
        }
        if !moved {
            break;
        }
    }
    for kind in ["fn", "struct", "enum", "trait", "union", "type"] {
        if let Some(rest) = t.strip_prefix(kind)
            && rest.starts_with(' ')
            && let Some(name) = ident_after(rest)
        {
            return Some((kind, name));
        }
    }
    for kind in ["const", "static"] {
        if let Some(rest) = t.strip_prefix(kind)
            && rest.starts_with(' ')
            && let Some(name) = ident_after(rest)
        {
            return Some((kind, name));
        }
    }
    None
}

fn ident_after(s: &str) -> Option<String> {
    let s = s.trim_start();
    let mut name = String::new();
    for ch in s.chars() {
        if ch.is_alphanumeric() || ch == '_' {
            name.push(ch);
        } else {
            break;
        }
    }
    if name.is_empty() { None } else { Some(name) }
}

/// The type an `impl` header implements: `impl Foo`, `impl<T> Foo<T>`,
/// `impl fmt::Display for Foo`.
fn impl_target(header: &str) -> Option<&str> {
    let rest = header.trim_start().strip_prefix("impl")?.trim_start();
    let mut rest = rest;
    if rest.starts_with('<') {
        let mut depth = 0;
        let mut end = 0;
        for (i, ch) in rest.char_indices() {
            match ch {
                '<' => depth += 1,
                '>' => {
                    depth -= 1;
                    if depth == 0 {
                        end = i + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        rest = &rest[end..];
    }
    let rest = rest.trim_start();
    let rest = match rest.find(" for ") {
        Some(i) => rest[i + 5..].trim_start(),
        None => rest,
    };
    let end = rest
        .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
        .unwrap_or(rest.len());
    let name = &rest[..end];
    if name.is_empty() {
        return None;
    }
    Some(name.rsplit("::").next().unwrap_or(name))
}

// ------------------------------------------------------------------ bodies

/// The lines an item owns: its declaration line through the brace that closes
/// the body it opens. A declaration that ends in `;` owns its own line.
fn body_span(lines: &[&str], start: usize) -> Option<(usize, usize)> {
    let mut depth = 0i32;
    let mut opened = false;
    for ln in start..=lines.len().min(start + 60) {
        for b in lines[ln - 1].bytes() {
            match b {
                b'{' => {
                    depth += 1;
                    opened = true;
                }
                b'}' => depth -= 1,
                b';' if !opened => return Some((start, ln)),
                _ => {}
            }
        }
        if opened && depth <= 0 {
            return Some((start, ln));
        }
    }
    Some((start, start))
}

// -------------------------------------------------------------------- uses

fn use_map(
    masked: &str,
    module: &str,
    package: &str,
    pkgs: &HashMap<String, &str>,
) -> HashMap<String, String> {
    let mut out = HashMap::new();
    let mut pending = String::new();
    for line in masked.split('\n') {
        let t = line.trim();
        if pending.is_empty() {
            let rest = t.strip_prefix("pub ").unwrap_or(t);
            let Some(rest) = rest.strip_prefix("use ") else { continue };
            pending.push_str(rest);
        } else {
            pending.push(' ');
            pending.push_str(t);
        }
        if !pending.contains(';') {
            continue;
        }
        let stmt = pending.trim_end_matches(';');
        expand_use(stmt, module, package, pkgs, &mut out);
        pending.clear();
    }
    out
}

fn expand_use(
    stmt: &str,
    module: &str,
    package: &str,
    pkgs: &HashMap<String, &str>,
    out: &mut HashMap<String, String>,
) {
    let stmt = stmt.trim();
    if let Some(open) = stmt.find('{')
        && let Some(close) = stmt.rfind('}')
    {
        let head = stmt[..open].trim_end_matches("::").trim();
        let inside = &stmt[open + 1..close];
        for part in split_top(inside) {
            let joined = if part.trim() == "self" {
                String::from(head)
            } else {
                format!("{head}::{}", part.trim())
            };
            expand_use(&joined, module, package, pkgs, out);
        }
        return;
    }
    let (path, alias) = match stmt.rsplit_once(" as ") {
        Some((p, a)) => (p.trim(), Some(a.trim())),
        None => (stmt, None),
    };
    if path.contains('*') {
        return;
    }
    let Some(rooted) = root_path(path, module, package, pkgs) else { return };
    let local = alias
        .map(str::to_string)
        .or_else(|| rooted.rsplit("::").next().map(str::to_string))
        .unwrap_or_default();
    if !local.is_empty() {
        out.insert(local, rooted);
    }
}

fn split_top(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for ch in s.chars() {
        match ch {
            '{' => {
                depth += 1;
                cur.push(ch);
            }
            '}' => {
                depth -= 1;
                cur.push(ch);
            }
            ',' if depth == 0 => {
                out.push(crate::map::trimmed(std::mem::take(&mut cur)));
            }
            _ => cur.push(ch),
        }
    }
    if !cur.trim().is_empty() {
        out.push(crate::map::trimmed(cur));
    }
    out
}

/// `crate::a::B` in module `pkg::x::y` is `pkg::a::B`; `super::B` is `pkg::x::B`.
/// A path that starts outside this workspace resolves to nothing, because the
/// tool has no way to read that source.
fn root_path(path: &str, module: &str, package: &str, pkgs: &HashMap<String, &str>) -> Option<String> {
    let mut segs: Vec<&str> = path.split("::").map(str::trim).collect();
    if segs.is_empty() || package.is_empty() {
        return None;
    }
    let first = segs.remove(0);
    let mut out: Vec<&str> = match first {
        "crate" => vec![package],
        "self" => module.split("::").collect(),
        "super" => {
            let mut v: Vec<&str> = module.split("::").collect();
            v.pop();
            v
        }
        other => vec![*pkgs.get(other)?],
    };
    out.extend(segs);
    Some(out.join("::"))
}

// ------------------------------------------------------------------ tokens

struct Tok<'a> {
    text: &'a str,
    qual: Option<&'a str>,
    dot: bool,
    /// Followed by `(`, so it is called.
    callish: bool,
    /// Starts with a capital, so it may name a type.
    typeish: bool,
}

/// Identifiers on a line, each with the `path::` before it, whether a `.`
/// touches it, and whether a `(` follows it. Those three are what tell a call
/// from a field name from a local.
fn tokens(line: &str, _ln: usize) -> Vec<Tok<'_>> {
    let b = line.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let text = &line[start..i];
            let mut j = start;
            while j > 0 && b[j - 1] == b' ' {
                j -= 1;
            }
            let mut dot = false;
            let mut qual = None;
            if j >= 2 && &b[j - 2..j] == b"::" {
                let mut k = j - 2;
                while k > 0 && b[k - 1] == b' ' {
                    k -= 1;
                }
                let end = k;
                while k > 0 && (b[k - 1].is_ascii_alphanumeric() || b[k - 1] == b'_' || b[k - 1] == b':')
                {
                    k -= 1;
                }
                let chain = line[k..end].trim_matches(':');
                if !chain.is_empty() {
                    qual = Some(chain);
                }
            } else if j >= 1 && b[j - 1] == b'.' {
                dot = true;
            }
            let mut k = i;
            while k < b.len() && b[k] == b' ' {
                k += 1;
            }
            let callish = k < b.len() && b[k] == b'(';
            let typeish = text.chars().next().is_some_and(|c| c.is_ascii_uppercase());
            if !KEYWORDS.contains(&text) {
                out.push(Tok { text, qual, dot, callish, typeish });
            }
        } else {
            i += 1;
        }
    }
    out
}

// --------------------------------------------------------------- resolving

fn resolve_item(
    index: &Index,
    tok: &Tok<'_>,
    module: &str,
    uses: &HashMap<String, String>,
    impl_ty: Option<&str>,
    pkgs: &HashMap<String, &str>,
) -> Res {
    let id = tok.text;
    if let Some(qual) = tok.qual {
        let qual = qual.trim();
        if qual == "Self"
            && let Some(ty) = impl_ty
            && let Some(r) = at(index, &format!("{module}::{ty}::{id}"))
        {
            return r;
        }
        if let Some(base) = uses.get(qual)
            && let Some(r) = at(index, &format!("{base}::{id}"))
        {
            return r;
        }
        if let Some(r) = at(index, &format!("{module}::{qual}::{id}")) {
            return r;
        }
        if let Some(rooted) = root_path(qual, module, module.split("::").next().unwrap_or(""), pkgs)
            && let Some(r) = at(index, &format!("{rooted}::{id}"))
        {
            return r;
        }
        if let Some(defs) = index.by_bare.get(qual)
            && defs.len() == 1
            && let Some(r) = at(index, &format!("{}::{id}", index.defs[defs[0]].qualified))
        {
            return r;
        }
    }
    if let Some(path) = uses.get(id)
        && let Some(r) = at(index, path)
    {
        return r;
    }
    if let Some(r) = at(index, &format!("{module}::{id}")) {
        return r;
    }
    if let Some(ty) = impl_ty
        && let Some(r) = at(index, &format!("{module}::{ty}::{id}"))
    {
        return r;
    }
    // Nothing narrowed it. A bare name is only allowed to stand for a definition
    // when it looks like one: a call, or a type. A field name or a local that
    // happens to match a function elsewhere is not evidence.
    if !tok.callish && !tok.typeish {
        return Res::None;
    }
    match index.by_bare.get(id) {
        Some(v) if v.len() == 1 => Res::One(v[0], true),
        Some(v) if v.len() > 1 => Res::Many(v.len()),
        _ => Res::None,
    }
}

fn at(index: &Index, qualified: &str) -> Option<Res> {
    match index.by_qualified.get(qualified) {
        Some(v) if v.len() == 1 => Some(Res::One(v[0], false)),
        Some(v) if v.len() > 1 => Some(Res::Many(v.len())),
        _ => None,
    }
}
