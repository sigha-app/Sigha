//! `cargo xtask map` and `cargo xtask find NAME`: the tree as text, for reading.
//!
//! The question these answer is "where is this, and who calls it", which is
//! otherwise a `grep` and four file reads. Everything is derived from the files
//! themselves at the moment it runs: no cache on disk, no index committed, no
//! list kept by hand that goes stale the day a module is renamed. That is why it
//! is cheap enough to run on every question - it reads about fourteen megabytes
//! of Rust once and prints - and why it never writes anything but stdout.
//!
//! Two readings of the same tree:
//!
//! - `map` prints the packages and the dependency edges their manifests declare,
//!   the module tree with line counts, and the public items of every module.
//! - `find NAME` prints where a name is defined and every line that mentions it.
//!
//! The module tree is the one the compiler sees, not the directory listing: it
//! follows `mod` declarations from each crate root, resolves them to `name.rs`,
//! `name/mod.rs` or a `#[path = "..."]` target, and treats an inline
//! `mod x { ... }` as a module with the lines inside it. A file nothing declares
//! appears in no tree, which is how the vendored decoder under `rutrix-codecs`
//! reads as absent rather than as forty modules.
//!
//! Nothing here parses Rust properly. It blanks comments and string literals
//! first, then reads declarations off the lines that are left, which is enough
//! for "where is it" and honest about its limits: a signature spread over five
//! lines is still found, because the name is on the first one; an item a macro
//! generates is not, because it is not in the file.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

thread_local! {
    /// One buffered writer for the whole run: a page of text is a few thousand
    /// lines, and a line at a time is a syscall at a time.
    pub(crate) static OUT: RefCell<std::io::BufWriter<std::io::Stdout>> =
        RefCell::new(std::io::BufWriter::new(std::io::stdout()));
}

/// Print one line. A closed pipe is not an error - `map | head` is how this is
/// meant to be read - so the first failed write ends the run quietly.
macro_rules! out {
    () => {
        crate::map::emit(format_args!(""))
    };
    ($($arg:tt)*) => {
        crate::map::emit(format_args!($($arg)*))
    };
}

/// The one place a line is written, so the macro works from any module without
/// the caller importing `Write`.
pub(crate) fn emit(args: std::fmt::Arguments<'_>) {
    let written = OUT.with(|o| writeln!(&mut *o.borrow_mut(), "{args}"));
    if written.is_err() {
        std::process::exit(0);
    }
}

pub(crate) use out;

/// Push what has been written so far, so a line printed before a long step is
/// on screen while that step runs.
/// The text with the whitespace at both ends taken off, in place: the bytes move
/// once instead of being copied into a second buffer.
pub(crate) fn trimmed(mut s: String) -> String {
    let lead = s.len() - s.trim_start().len();
    s.drain(..lead);
    let tail = s.trim_end().len();
    s.truncate(tail);
    s
}

pub(crate) fn flush() {
    let _ = OUT.with(|o| o.borrow_mut().flush());
}

/// One package, as its manifest declares it.
pub(crate) struct Package {
    pub(crate) name: String,
    pub(crate) dir: PathBuf,
    pub(crate) lib: Option<PathBuf>,
    pub(crate) bins: Vec<PathBuf>,
    pub(crate) deps: Vec<Dep>,
}

pub(crate) struct Dep {
    pub(crate) alias: String,
    pub(crate) path: Option<String>,
    /// The manifest table it was declared in. Only three tables declare a
    /// dependency, so this is the literal rather than a copy of the header.
    pub(crate) section: &'static str,
}

/// One module in the tree the compiler sees.
pub(crate) struct ModNode {
    pub(crate) name: String,
    pub(crate) path: String,
    pub(crate) file: PathBuf,
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) inline: bool,
    pub(crate) cfg: Option<String>,
    pub(crate) children: Vec<ModNode>,
    /// Lines of this module itself, excluding inline modules nested in it.
    pub(crate) own: usize,
    /// Lines of this module and everything under it.
    pub(crate) sub: usize,
}

/// A public item found on one line.
pub(crate) struct Sym {
    pub(crate) file: PathBuf,
    pub(crate) line: usize,
    pub(crate) kind: &'static str,
    pub(crate) name: String,
    pub(crate) vis: String,
    pub(crate) module: String,
    pub(crate) test: bool,
}

/// One file, read and masked once. Every reading below shares this, so the tree
/// is read from disk once per run however many sections are printed.
pub(crate) struct Source {
    pub(crate) text: String,
    pub(crate) masked: String,
    pub(crate) lines: usize,
}

#[derive(Default)]
pub(crate) struct Sources {
    pub(crate) map: HashMap<PathBuf, Source>,
}

impl Sources {
    pub(crate) fn get(&mut self, path: &Path) -> &Source {
        if !self.map.contains_key(path) {
            let text = fs::read_to_string(path).unwrap_or_default();
            let masked = mask(&text);
            let lines = count_lines(&text);
            self.map.insert(path.to_path_buf(), Source { text, masked, lines });
        }
        &self.map[path]
    }
}

pub(crate) struct Tree {
    pub(crate) root: PathBuf,
    pub(crate) packages: Vec<Package>,
    /// (from, to, manifest section, the name it is imported under). The section
    /// is one of three literals, so it is stored as the literal and not copied.
    pub(crate) edges: Vec<(String, String, &'static str, String)>,
    /// One entry per tree root: (package, lib or binary target).
    pub(crate) modules: Vec<(String, ModNode)>,
    /// Module regions per file, so a line can be named by the module holding it.
    pub(crate) by_file: HashMap<PathBuf, Vec<(usize, usize, String, bool)>>,
}

pub fn run(args: &[String]) -> i32 {
    let Some(verb) = args.first().map(|s| s.as_str()) else {
        usage();
        return 2;
    };
    match verb {
        "map" => map(&args[1..]),
        "find" => find(&args[1..]),
        other => {
            eprintln!("xtask map: `{other}` is not a reading command; use map or find");
            usage();
            2
        }
    }
}

fn usage() {
    eprintln!("usage: cargo xtask map [--no-symbols] [--root DIR]");
    eprintln!("       cargo xtask find NAME [--root DIR] [--defs-only]");
}

pub(crate) fn root_of(args: &[String]) -> PathBuf {
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--root"
            && let Some(p) = args.get(i + 1) {
                return PathBuf::from(p);
            }
        i += 1;
    }
    crate::repo_root().unwrap_or_else(|| std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")))
}

pub(crate) fn rel(root: &Path, p: &Path) -> String {
    p.strip_prefix(root).unwrap_or(p).to_string_lossy().replace('\\', "/")
}

// ---------------------------------------------------------------- manifests

/// Every `Cargo.toml` under the root, without walking into `.git`, `target` or
/// a vendor directory: a vendored copy of someone else's crate is not a package
/// of this workspace, and its manifest would only add noise.
fn manifests(root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    walk_manifests(root, 0, &mut out);
    out.sort();
    out
}

fn walk_manifests(dir: &Path, depth: usize, out: &mut Vec<PathBuf>) {
    if depth > 4 {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else { return };
    let mut dirs = Vec::new();
    for entry in entries.flatten() {
        let p = entry.path();
        let file_name = entry.file_name();
        let name = file_name.to_string_lossy();
        if p.is_dir() {
            if name == ".git" || name == "target" || name == "vendor" || name.starts_with('.') {
                continue;
            }
            dirs.push(p);
        } else if name == "Cargo.toml" {
            out.push(p);
        }
    }
    dirs.sort();
    for d in dirs {
        walk_manifests(&d, depth + 1, out);
    }
}

fn parse_manifest(path: &Path) -> Option<Package> {
    let text = fs::read_to_string(path).ok()?;
    let dir = path.parent()?.to_path_buf();
    let mut name: &str = "";
    let mut lib_path: Option<&str> = None;
    let mut bins: Vec<&str> = Vec::new();
    let mut deps: Vec<Dep> = Vec::new();
    let mut section: &str = "";
    for line in text.lines() {
        let s = line.trim();
        if s.starts_with('[') {
            section = s.trim_matches(|c| c == '[' || c == ']');
            if section == "bin" {
                bins.push("");
            }
            continue;
        }
        if s.is_empty() || s.starts_with('#') {
            continue;
        }
        let Some((key, value)) = s.split_once('=') else { continue };
        let key = key.trim();
        let value = value.trim();
        match section {
            "package" if key == "name" => name = unquote(value),
            "lib" if key == "path" => lib_path = Some(unquote(value)),
            "bin" if key == "path" => {
                if let Some(slot) = bins.last_mut() {
                    *slot = unquote(value);
                }
            }
            "dependencies" | "dev-dependencies" | "build-dependencies" => {
                let path = value
                    .trim_start_matches(|c: char| c == '{' || c.is_whitespace())
                    .split(',')
                    .map(str::trim)
                    .find_map(|part| {
                        let rest = part.strip_prefix("path")?;
                        Some(unquote(rest.trim_start_matches([' ', '='])))
                    });
                // copy at the boundary: a dep outlives the manifest text
                deps.push(Dep {
                    alias: String::from(key),
                    path: path.map(String::from),
                    section: dep_section(section),
                });
            }
            _ => {}
        }
    }
    if name.is_empty() {
        return None;
    }
    Some(Package {
        // copy at the boundary: a package outlives the manifest text
        name: String::from(name),
        lib: lib_path.map(|p| dir.join(p)),
        bins: bins.into_iter().filter(|b| !b.is_empty()).map(|b| dir.join(b)).collect(),
        dir,
        deps,
    })
}

/// The first quoted string in a manifest value: `name = "x"`, `path = "y" }`,
/// `version = "1.0"`.
fn unquote(v: &str) -> &str {
    let v = v.trim();
    if let Some(start) = v.find('"')
        && let Some(len) = v[start + 1..].find('"')
    {
        return &v[start + 1..start + 1 + len];
    }
    v.trim_matches('\'')
}

// ---------------------------------------------------------------- masking

/// Blank comments, string literals and character literals, keeping every byte
/// position and every newline, so a line number in the masked text is a line
/// number in the file. Braces inside a string stop being braces, which is what
/// makes counting them safe.
fn mask(text: &str) -> String {
    let b = text.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
        } else if c == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
            let mut depth = 1;
            out.push(b' ');
            out.push(b' ');
            i += 2;
            while i < b.len() && depth > 0 {
                if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'*' {
                    depth += 1;
                    out.push(b' ');
                    out.push(b' ');
                    i += 2;
                } else if b[i] == b'*' && i + 1 < b.len() && b[i + 1] == b'/' {
                    depth -= 1;
                    out.push(b' ');
                    out.push(b' ');
                    i += 2;
                } else {
                    out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                }
            }
        } else if c == b'r' && i + 1 < b.len() && (b[i + 1] == b'"' || b[i + 1] == b'#') {
            let mut j = i + 1;
            let mut hashes = 0;
            while j < b.len() && b[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < b.len() && b[j] == b'"' {
                j += 1;
                loop {
                    if j >= b.len() {
                        break;
                    }
                    if b[j] == b'"' {
                        let mut k = j + 1;
                        let mut h = 0;
                        while k < b.len() && b[k] == b'#' && h < hashes {
                            h += 1;
                            k += 1;
                        }
                        if h == hashes {
                            j = k;
                            break;
                        }
                    }
                    j += 1;
                }
                for &ch in &b[i..j.min(b.len())] {
                    out.push(if ch == b'\n' { b'\n' } else { b' ' });
                }
                i = j;
            } else {
                out.push(c);
                i += 1;
            }
        } else if c == b'"' {
            let mut j = i + 1;
            while j < b.len() {
                if b[j] == b'\\' {
                    j += 2;
                    continue;
                }
                if b[j] == b'"' {
                    j += 1;
                    break;
                }
                j += 1;
            }
            for &ch in &b[i..j.min(b.len())] {
                out.push(if ch == b'\n' { b'\n' } else { b' ' });
            }
            i = j;
        } else if c == b'\'' {
            if i + 1 < b.len() && b[i + 1] == b'\\' {
                let mut j = i + 2;
                while j < b.len() && b[j] != b'\'' {
                    j += 1;
                }
                j = (j + 1).min(b.len());
                out.resize(out.len() + (j - i), b' ');
                i = j;
            } else if i + 2 < b.len() && b[i + 2] == b'\'' {
                out.push(b' ');
                out.push(b' ');
                out.push(b' ');
                i += 3;
            } else {
                out.push(c);
                i += 1;
            }
        } else {
            out.push(c);
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn count_lines(text: &str) -> usize {
    if text.is_empty() {
        return 0;
    }
    text.matches('\n').count() + usize::from(!text.ends_with('\n'))
}

// ---------------------------------------------------------------- modules

struct Decl {
    name: String,
    inline: bool,
    start: usize,
    end: usize,
    path_attr: Option<String>,
    cfg: Option<String>,
}

/// Every `mod x;` and `mod x { ... }` in one file, with the attributes above it.
fn parse_mods(src: &Source) -> Vec<Decl> {
    let mlines: Vec<&str> = src.masked.split('\n').collect();
    let rlines: Vec<&str> = src.text.split('\n').collect();
    let mut decls = Vec::new();
    let mut attrs: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < mlines.len() {
        let s = mlines[i].trim();
        if s.starts_with("#[") && s.ends_with(']') {
            attrs.push(rlines.get(i).unwrap_or(&"").trim());
            i += 1;
            continue;
        }
        if let Some((name, inline)) = mod_decl(s) {
            // copy at the boundary: a decl outlives the file text
            let cfg = attrs.iter().find_map(|a| cfg_of(a)).map(String::from);
            let path_attr = attrs.iter().find_map(|a| path_of(a)).map(String::from);
            if inline {
                let mut depth = 0i32;
                let mut started = false;
                let mut end = i + 1;
                for (j, line) in mlines.iter().enumerate().skip(i) {
                    for ch in line.bytes() {
                        if ch == b'{' {
                            depth += 1;
                            started = true;
                        } else if ch == b'}' {
                            depth -= 1;
                        }
                    }
                    if started && depth == 0 {
                        end = j + 1;
                        break;
                    }
                }
                decls.push(Decl { name: String::from(name), inline, start: i + 1, end, path_attr, cfg });
                i += 1;
                continue;
            }
            decls.push(Decl { name: String::from(name), inline, start: i + 1, end: i + 1, path_attr, cfg });
        }
        if !s.is_empty() {
            attrs.clear();
        }
        i += 1;
    }
    decls
}

/// `pub mod foo;`, `mod foo {`, `pub(crate) mod foo;` - the name and whether it
/// opens a body on this line.
fn mod_decl(s: &str) -> Option<(&str, bool)> {
    let mut t = s;
    if let Some(rest) = t.strip_prefix("pub") {
        let rest = rest.trim_start();
        if rest.starts_with('(') {
            let close = rest.find(')')?;
            t = rest[close + 1..].trim_start();
        } else {
            t = rest;
        }
    }
    let rest = t.strip_prefix("mod ")?.trim();
    let (name, inline) = if let Some(n) = rest.strip_suffix(';') {
        (n.trim(), false)
    } else {
        let n = rest.strip_suffix('{')?;
        (n.trim(), true)
    };
    if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return None;
    }
    Some((name, inline))
}

/// The table a dependency was declared in, as the literal it is recorded under.
/// Only these three tables declare a dependency, so nothing else can reach here.
fn dep_section(section: &str) -> &'static str {
    match section {
        "dev-dependencies" => "dev-dependencies",
        "build-dependencies" => "build-dependencies",
        _ => "dependencies",
    }
}

fn cfg_of(attr: &str) -> Option<&str> {
    Some(attr.strip_prefix("#[cfg(")?.strip_suffix(")]")?.trim())
}

fn path_of(attr: &str) -> Option<&str> {
    let inner = attr.strip_prefix("#[path")?.trim().strip_prefix('=')?.trim();
    Some(unquote(inner.trim_end_matches(']').trim()))
}

fn build_file(src: &mut Sources, file: &Path, dir: &Path, name: String, path: String, cfg: Option<String>) -> ModNode {
    let source = src.get(file);
    let nlines = source.lines;
    let decls = parse_mods(source);
    let mut node = ModNode {
        name,
        path,
        file: file.to_path_buf(),
        start: 1,
        end: nlines,
        inline: false,
        cfg,
        children: Vec::new(),
        own: 0,
        sub: 0,
    };
    node.children = build_children(src, file, dir, &node.path, &decls, 1, nlines);
    let inline_lines: usize = node
        .children
        .iter()
        .filter(|c| c.inline && c.file == node.file)
        .map(|c| c.end.saturating_sub(c.start) + 1)
        .sum();
    node.own = nlines.saturating_sub(inline_lines);
    node.sub = node.own + node.children.iter().map(|c| c.sub).sum::<usize>();
    node
}

fn build_children(
    src: &mut Sources,
    file: &Path,
    dir: &Path,
    parent: &str,
    decls: &[Decl],
    lo: usize,
    hi: usize,
) -> Vec<ModNode> {
    let mut out = Vec::new();
    let mut claimed_to = 0usize;
    for d in decls {
        if d.start < lo || d.start > hi {
            continue;
        }
        // A declaration inside an inline body is a child of that body, not a
        // second child of the file: the recursion below takes it.
        if d.start <= claimed_to {
            continue;
        }
        let path = format!("{parent}::{}", d.name);
        // A module's children live in a directory named after it, whether the
        // module came from a file or from an inline body: `mod a;` in `a.rs`
        // looks for `a/b.rs`, and so does `mod a { mod b; }`.
        let child_dir = dir.join(&d.name);
        if d.inline {
            let children =
                build_children(src, file, &child_dir, &path, decls, d.start + 1, d.end.saturating_sub(1));
            let mut node = ModNode {
                name: String::from(d.name.as_str()),
                path,
                file: file.to_path_buf(),
                start: d.start,
                end: d.end,
                inline: true,
                cfg: d.cfg.as_ref().map(String::from),
                children,
                own: 0,
                sub: 0,
            };
            let inline_lines: usize = node
                .children
                .iter()
                .filter(|c| c.inline && c.file == node.file)
                .map(|c| c.end.saturating_sub(c.start) + 1)
                .sum();
            let region = d.end.saturating_sub(d.start) + 1;
            node.own = region.saturating_sub(inline_lines);
            node.sub = node.own + node.children.iter().map(|c| c.sub).sum::<usize>();
            out.push(node);
            claimed_to = d.end;
            continue;
        }
        let target = match &d.path_attr {
            // `#[path = "..."]` is relative to the directory the file itself is
            // in, not to the module directory a plain `mod x;` resolves against.
            Some(p) => file.parent().unwrap_or(dir).join(p),
            None => {
                let flat = dir.join(format!("{}.rs", d.name));
                let nested = dir.join(&d.name).join("mod.rs");
                if !flat.is_file() && nested.is_file() { nested } else { flat }
            }
        };
        if target.is_file() {
            out.push(build_file(src, &target, &child_dir, String::from(d.name.as_str()), path, d.cfg.as_ref().map(String::from)));
        }
    }
    out
}

fn flatten<'a>(node: &'a ModNode, depth: usize, out: &mut Vec<(usize, &'a ModNode)>) {
    out.push((depth, node));
    for c in &node.children {
        flatten(c, depth + 1, out);
    }
}

/// Record every module region of a file, so a line can be named by the module
/// that holds it, innermost first.
fn record_regions(node: &ModNode, test: bool, out: &mut HashMap<PathBuf, Vec<(usize, usize, String, bool)>>) {
    let test = test || node.cfg.as_deref().is_some_and(|c| c.contains("test"));
    out.entry(PathBuf::from(&node.file))
        .or_default()
        .push((node.start, node.end, String::from(node.path.as_str()), test));
    for c in &node.children {
        record_regions(c, test, out);
    }
}

pub(crate) fn module_at<'a>(tree: &'a Tree, file: &Path, line: usize) -> (&'a str, bool) {
    let Some(list) = tree.by_file.get(file) else { return ("", false) };
    let mut best: Option<(usize, &str, bool)> = None;
    for (start, end, path, test) in list {
        if *start <= line && line <= *end {
            let span = end.saturating_sub(*start);
            if best.as_ref().is_none_or(|(s, _, _)| span <= *s) {
                best = Some((span, path.as_str(), *test));
            }
        }
    }
    match best {
        Some((_, path, test)) => (path, test),
        None => ("", false),
    }
}

// ---------------------------------------------------------------- symbols

/// The public items on one line: `(kind, name, visibility)`.
fn decl_of(line: &str) -> Option<(&'static str, String, String)> {
    let t = line.trim_start();
    let mut rest = t.strip_prefix("pub")?;
    let mut vis = String::from("pub");
    if rest.starts_with('(') {
        let close = rest.find(')')?;
        vis = format!("pub{}", &rest[..close + 1]);
        rest = &rest[close + 1..];
    }
    let mut tokens = rest.split_whitespace();
    while let Some(tok) = tokens.next() {
        let kind = match tok {
            "fn" => "fn",
            "struct" => "struct",
            "enum" => "enum",
            "trait" => "trait",
            "union" => "union",
            "const" | "async" | "unsafe" | "extern" | "default" | "auto" => continue,
            _ => return None,
        };
        let next = tokens.next()?;
        let name: String = next.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
        if name.is_empty() {
            return None;
        }
        return Some((kind, name, vis));
    }
    None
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

pub(crate) fn symbols_in(tree: &Tree, src: &mut Sources, file: &Path, out: &mut Vec<Sym>) {
    let source = src.get(file);
    let mut depth: i32 = 0;
    let mut impls: Vec<(i32, String)> = Vec::new();
    for (i, line) in source.masked.split('\n').enumerate() {
        let mut opens = 0i32;
        let mut closes = 0i32;
        for b in line.bytes() {
            if b == b'{' {
                opens += 1;
            } else if b == b'}' {
                closes += 1;
            }
        }
        let trimmed = line.trim_start();
        if trimmed.starts_with("impl")
            && (trimmed.len() == 4 || trimmed.as_bytes()[4] == b' ' || trimmed.as_bytes()[4] == b'<')
            && opens > closes
            && let Some(target) = impl_target(trimmed)
        {
            // copy at the boundary: the impl stack outlives the line it was read from
            impls.push((depth + 1, String::from(target)));
        }
        if let Some((kind, name, vis)) = decl_of(line) {
            let name = match impls.last() {
                Some((_, target)) if kind == "fn" => format!("{target}::{name}"),
                _ => name,
            };
            let (module, test) = module_at(tree, file, i + 1);
            let module = if module.is_empty() { rel(&tree.root, file) } else { String::from(module) };
            out.push(Sym { file: file.to_path_buf(), line: i + 1, kind, name, vis, module, test });
        }
        depth += opens - closes;
        while impls.last().is_some_and(|(d, _)| *d > depth) {
            impls.pop();
        }
    }
}

// ---------------------------------------------------------------- reading

pub(crate) fn read_tree(root: &Path) -> (Tree, Sources) {
    let mut src = Sources::default();
    let mut packages = Vec::new();
    for path in manifests(root) {
        if let Some(p) = parse_manifest(&path) {
            packages.push(p);
        }
    }
    packages.sort_by(|a, b| a.name.cmp(&b.name));

    // The directory of each package, canonical, with its name borrowed: this is
    // a lookup table for the edges below, not a second copy of the tree.
    let by_dir: Vec<(PathBuf, &str)> = packages
        .iter()
        .map(|p| (p.dir.canonicalize().unwrap_or_else(|_| PathBuf::from(p.dir.as_path())), p.name.as_str()))
        .collect();
    let mut edges = Vec::new();
    for p in &packages {
        for d in &p.deps {
            let Some(path) = &d.path else { continue };
            let target = p.dir.join(path);
            let target = target.canonicalize().unwrap_or(target);
            let to = by_dir
                .iter()
                .find(|(dir, _)| *dir == target)
                .map(|(_, n)| *n)
                .unwrap_or(path.as_str());
            // copy at the boundary: the edge list outlives the manifests
            edges.push((
                String::from(p.name.as_str()),
                String::from(to),
                d.section,
                String::from(d.alias.as_str()),
            ));
        }
    }
    edges.sort();

    let mut modules = Vec::new();
    let mut by_file: HashMap<PathBuf, Vec<(usize, usize, String, bool)>> = HashMap::new();
    for p in &packages {
        // copy at the boundary: a root label is owned by the module it names
        let mut roots: Vec<(String, PathBuf)> = Vec::new();
        if let Some(lib) = &p.lib {
            roots.push((String::from(p.name.as_str()), PathBuf::from(lib.as_path())));
        } else if p.dir.join("src/lib.rs").is_file() {
            roots.push((String::from(p.name.as_str()), p.dir.join("src/lib.rs")));
        }
        for bin in &p.bins {
            let stem = bin.file_stem().unwrap_or_default().to_string_lossy();
            roots.push((format!("{}::{}", p.name, stem), PathBuf::from(bin.as_path())));
        }
        if roots.is_empty() {
            let main = p.dir.join("src/main.rs");
            if main.is_file() {
                roots.push((String::from(p.name.as_str()), main));
            }
        }
        // Auto-discovered binaries: `src/bin/*.rs` with no `[[bin]]` table.
        if let Ok(entries) = fs::read_dir(p.dir.join("src/bin")) {
            let mut found: Vec<PathBuf> = entries
                .flatten()
                .map(|e| e.path())
                .filter(|q| q.extension().is_some_and(|e| e == "rs"))
                .collect();
            found.sort();
            for f in found {
                let stem = f.file_stem().unwrap_or_default().to_string_lossy();
                let label = format!("{}::{}", p.name, stem);
                if !roots.iter().any(|(l, _)| *l == label) {
                    roots.push((label, f));
                }
            }
        }
        for (label, file) in roots {
            let dir = file.parent().map(Path::to_path_buf).unwrap_or_else(|| PathBuf::from(p.dir.as_path()));
            let node = build_file(&mut src, &file, &dir, String::from(label.as_str()), label, None);
            record_regions(&node, false, &mut by_file);
            modules.push((String::from(p.name.as_str()), node));
        }
    }
    (Tree { root: root.to_path_buf(), packages, edges, modules, by_file }, src)
}

/// Every file a tree reaches, plus every `.rs` under a package's `src` that no
/// `mod` reaches, so a dead file's items are still findable.
pub(crate) fn tree_files(tree: &Tree, src: &mut Sources) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = Vec::new();
    fn collect(node: &ModNode, out: &mut Vec<PathBuf>) {
        if !out.contains(&node.file) {
            out.push(PathBuf::from(&node.file));
        }
        for c in &node.children {
            collect(c, out);
        }
    }
    for (_, node) in &tree.modules {
        collect(node, &mut out);
    }
    for pkg in &tree.packages {
        let mut stack = vec![pkg.dir.join("src")];
        while let Some(d) = stack.pop() {
            let Ok(entries) = fs::read_dir(&d) else { continue };
            for entry in entries.flatten() {
                let p = entry.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|e| e == "rs") && !out.contains(&p) {
                    out.push(p);
                }
            }
        }
    }
    // Read them all once here, so the sections below share one pass over disk.
    for f in &out {
        src.get(f);
    }
    out.sort();
    out
}

/// Files and lines of every `.rs` under a directory, orphans included.
fn count_sources(src: &mut Sources, dir: &Path) -> (usize, usize) {
    let mut files = 0;
    let mut lines = 0;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(entries) = fs::read_dir(&d) else { continue };
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|e| e == "rs") {
                files += 1;
                lines += src.get(&p).lines;
            }
        }
    }
    (files, lines)
}

fn map(args: &[String]) -> i32 {
    let root = root_of(args);
    let want_symbols = !args.iter().any(|a| a == "--no-symbols");
    let (tree, mut src) = read_tree(&root);
    if tree.packages.is_empty() {
        eprintln!("xtask map: no Cargo.toml found under {}", root.display());
        return 2;
    }
    let mut totals = (0usize, 0usize);
    let mut per_package: Vec<(usize, usize, usize)> = Vec::new();
    for p in &tree.packages {
        let (files, lines) = count_sources(&mut src, &p.dir.join("src"));
        totals.0 += files;
        totals.1 += lines;
        let modules: usize = tree
            .modules
            .iter()
            .filter(|(name, _)| *name == p.name)
            .map(|(_, n)| {
                let mut v = Vec::new();
                flatten(n, 0, &mut v);
                v.len() - 1
            })
            .sum();
        per_package.push((files, lines, modules));
    }
    let total_modules: usize = per_package.iter().map(|(_, _, m)| *m).sum();
    out!(
        "{} packages, {} files, {} lines, {} modules below the crate roots",
        tree.packages.len(),
        totals.0,
        totals.1,
        total_modules
    );
    out!();

    out!("== packages ==========================================================");
    out!("{:<14} {:>9} {:>6} {:>8}  {}", "package", "lines", "files", "modules", "target");
    for (p, (files, lines, modules)) in tree.packages.iter().zip(per_package.iter()) {
        let has_lib = p.lib.is_some() || p.dir.join("src/lib.rs").is_file();
        let roots = tree.modules.iter().filter(|(name, _)| *name == p.name).count();
        let target: Cow<str> = match (has_lib, roots) {
            (true, 0) | (true, 1) => Cow::Borrowed("lib"),
            (false, 0) | (false, 1) => Cow::Borrowed("bin"),
            (false, n) => Cow::Owned(format!("{n} bins")),
            (true, n) => Cow::Owned(format!("lib + {} bins", n - 1)),
        };
        out!("{:<14} {:>9} {:>6} {:>8}  {}", p.name, lines, files, modules, target);
    }
    out!();

    out!("== edges ({}) ========================================================", tree.edges.len());
    for (from, to, section, alias) in &tree.edges {
        let tag: Cow<str> = if *section == "dependencies" {
            Cow::Borrowed("")
        } else {
            Cow::Owned(format!("  [{section}]"))
        };
        let as_name: Cow<str> = if alias == to {
            Cow::Borrowed("")
        } else {
            Cow::Owned(format!("  as {alias}"))
        };
        out!("{from:<14} -> {to:<14}{as_name}{tag}");
    }
    out!();

    out!("== module tree =======================================================");
    for (_, node) in &tree.modules {
        let mut flat = Vec::new();
        flatten(node, 0, &mut flat);
        out!("{}  {} lines, {} modules", node.path, node.sub, flat.len() - 1);
        for (depth, m) in &flat {
            let cfg = m.cfg.as_ref().map(|c| format!("  #[cfg({c})]")).unwrap_or_default();
            let kind = if m.inline { " (inline)" } else { "" };
            out!("{:>9}  {:indent$}{}{}{}", m.own, "", m.name, kind, cfg, indent = depth * 2);
        }
        out!();
    }

    if !want_symbols {
        return 0;
    }
    let files = tree_files(&tree, &mut src);
    let mut syms: Vec<Sym> = Vec::new();
    for file in &files {
        symbols_in(&tree, &mut src, file, &mut syms);
    }
    syms.sort_by(|a, b| (a.file.as_path(), a.line).cmp(&(b.file.as_path(), b.line)));

    out!("== symbols ({}) =====================================================", syms.len());
    let mut current: Option<&str> = None;
    for s in &syms {
        if current != Some(s.module.as_str()) {
            current = Some(s.module.as_str());
            out!();
            out!("{}{}", s.module, if s.test { "   [cfg(test)]" } else { "" });
        }
        let vis = if s.vis == "pub" { String::new() } else { format!(" ({})", s.vis) };
        out!("  {:<8} {:<44} {:>6}  {}{}", s.kind, s.name, s.line, rel(&tree.root, &s.file), vis);
    }
    0
}

fn find(args: &[String]) -> i32 {
    let Some(name) = args.iter().find(|a| !a.starts_with("--")).map(|a| a.as_str()) else {
        eprintln!("usage: cargo xtask find NAME [--root DIR] [--defs-only]");
        return 2;
    };
    let defs_only = args.iter().any(|a| a == "--defs-only");
    let root = root_of(args);
    let (tree, mut src) = read_tree(&root);

    let mut defs: Vec<Sym> = Vec::new();
    let mut hits: Vec<(String, usize, String, bool)> = Vec::new();
    for file in tree_files(&tree, &mut src) {
        let mut syms = Vec::new();
        symbols_in(&tree, &mut src, &file, &mut syms);
        for s in syms {
            if s.name == name || s.name.rsplit("::").next() == Some(name) {
                defs.push(s);
            }
        }
        if defs_only {
            continue;
        }
        let source = src.get(&file);
        let mlines: Vec<&str> = source.masked.split('\n').collect();
        for (i, line) in source.text.split('\n').enumerate() {
            if !line.contains(name) || !mentions(line, name) {
                continue;
            }
            // A mention only in a comment or a string is still worth seeing,
            // but it is not a call, so it is marked.
            let in_code = mlines.get(i).is_some_and(|m| mentions(m, name));
            // copy at the boundary: a hit outlives the file text it was read from
            hits.push((rel(&root, &file), i + 1, String::from(line.trim()), !in_code));
        }
    }

    out!("{name}: {} definitions, {} lines mention it", defs.len(), hits.len());
    if !defs.is_empty() {
        out!();
        out!("== defined ==========================================================");
        for d in &defs {
            let vis = if d.vis == "pub" { String::new() } else { format!(" ({})", d.vis) };
            out!("  {}:{}  {} {}{}", rel(&root, &d.file), d.line, d.kind, d.name, vis);
        }
    }
    if !defs_only {
        out!();
        out!("== mentioned ========================================================");
        for (file, line, text, comment_only) in &hits {
            let tag = if *comment_only { "  (comment or string)" } else { "" };
            let text: Cow<str> = if text.chars().count() > 96 {
                let cut: String = text.chars().take(93).collect();
                Cow::Owned(format!("{cut}..."))
            } else {
                Cow::Borrowed(text.as_str())
            };
            out!("  {file}:{line}{tag}  {text}");
        }
    }
    0
}

/// Whether `name` appears in `line` as a whole word, so `path` does not match
/// `paths` or `normalize_path`.
pub(crate) fn mentions(line: &str, name: &str) -> bool {
    let b = line.as_bytes();
    let n = name.as_bytes();
    if n.is_empty() || b.len() < n.len() {
        return false;
    }
    let mut i = 0;
    while i + n.len() <= b.len() {
        if &b[i..i + n.len()] == n {
            let before_ok = i == 0 || !(b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
            let after = i + n.len();
            let after_ok = after >= b.len() || !(b[after].is_ascii_alphanumeric() || b[after] == b'_');
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}
