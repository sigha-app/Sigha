//! `cargo xtask corpus --vocab`: the vocabulary the corpus builder derives.
//!
//! The builder started life as `tools/build_new_corpus.py`, the only Python in a tree whose
//! premise is that there is none. This is its Rust port, written in the order the pieces can be
//! checked rather than the order the Python runs: the vocabulary derivation first, because it is
//! a pure function of `crates/burhan/library.proofs` and the names it produces are a file the
//! lane already has, so the port can be held against it byte for byte before anything else is
//! written.
//!
//! Four scanners, which are four regexes in the Python and four passes here because the tree has
//! no dependencies: a cited entry (`cite <name>` in a step), a tactic (the first word of any
//! other step line when it is `[a-z_]+`), a predicate (a capitalised identifier before `(`), and
//! a function (three or more characters, lowercase first, before `(`).

const LIBRARY: &str = "crates/burhan/library.proofs";
const NAMES: &str = "crates/rutrix/data/new/names.txt";
const BOOKS: &str = "crates/rutrix/data/books";
const USAGE: &str = "usage: cargo xtask corpus --vocab|--splits|--check";

/// The four name sets, kept apart because the Python prints them apart and the counts are the
/// only record of which scanner found what.
#[derive(Default)]
pub struct Names {
    pub cited: Vec<String>,
    pub tactics: Vec<String>,
    pub predicates: Vec<String>,
    pub functions: Vec<String>,
}

impl Names {
    /// Every name, sorted, deduplicated across the four scanners.
    pub fn all(&self) -> Vec<String> {
        let mut all: Vec<String> = self
            .cited
            .iter()
            .chain(&self.tactics)
            .chain(&self.predicates)
            .chain(&self.functions)
            .cloned()
            .collect();
        all.sort();
        all.dedup();
        all
    }
}

/// The names in the library, by scanner.
pub fn names_in(text: &str) -> Names {
    let mut names = Names::default();
    let mut in_steps = false;
    for line in text.lines() {
        if line.starts_with("steps:") {
            in_steps = true;
            continue;
        }
        if line.starts_with("===") {
            in_steps = false;
        }
        if let Some(goal) = line.strip_prefix("goal:") {
            for name in identifiers_before_paren(goal) {
                if name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    names.predicates.push(name);
                } else if name.len() >= 3 {
                    names.functions.push(name);
                }
            }
        }
        if in_steps && line.trim_start().starts_with("cite ") {
            if let Some(name) = line.trim().strip_prefix("cite ").and_then(|rest| rest.split_whitespace().next()) {
                names.cited.push(name.to_string());
            }
        }
        if in_steps && line.starts_with("  ") && !line.trim().is_empty() {
            if let Some(word) = line.trim().split_whitespace().next() {
                if !word.is_empty() && word.chars().all(|c| c.is_ascii_lowercase() || c == '_') {
                    names.tactics.push(word.to_string());
                }
            }
        }
    }
    for set in [&mut names.cited, &mut names.tactics, &mut names.predicates, &mut names.functions] {
        set.sort();
        set.dedup();
    }
    names
}

/// Every identifier in `text` that is followed by `(`, spaces allowed between.
fn identifiers_before_paren(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < chars.len() {
        if !chars[at].is_ascii_alphabetic() {
            at += 1;
            continue;
        }
        let start = at;
        while at < chars.len() && (chars[at].is_ascii_alphanumeric() || chars[at] == '_') {
            at += 1;
        }
        let name: String = chars[start..at].iter().collect();
        let mut look = at;
        while look < chars.len() && chars[look] == ' ' {
            look += 1;
        }
        if look < chars.len() && chars[look] == '(' {
            out.push(name);
        }
    }
    out
}

/// The two hash splits, the way the builder takes them: sort by the sha256 of the name, hold out
/// the tail.
pub struct Splits {
    pub books_train: Vec<String>,
    pub books_held: Vec<String>,
    pub entries_train: Vec<String>,
    pub entries_held: Vec<String>,
}

pub fn splits(books: &[String], entries: &[String]) -> Splits {
    let sorted = |items: &[String]| -> Vec<String> {
        let mut out: Vec<(String, String)> = items
            .iter()
            .map(|item| (hex(&rutrix_hash::sha2::sha256(item.as_bytes())), item.clone()))
            .collect();
        out.sort();
        out.into_iter().map(|(_, item)| item).collect()
    };
    let books_sorted = sorted(books);
    let entries_sorted = sorted(entries);
    let split = |items: Vec<String>, held: usize| {
        let at = items.len().saturating_sub(held);
        (items[..at].to_vec(), items[at..].to_vec())
    };
    let (books_train, books_held) = split(books_sorted, 8);
    let (entries_train, entries_held) = split(entries_sorted, 44);
    Splits { books_train, books_held, entries_train, entries_held }
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        out.push_str(&format!("{byte:02x}"));
    }
    out
}

/// The book file names in `BOOKS`.
fn book_names() -> Result<Vec<String>, String> {
    let entries = std::fs::read_dir(BOOKS).map_err(|error| format!("cannot read {BOOKS}: {error}"))?;
    let mut names: Vec<String> = entries
        .flatten()
        .filter(|entry| entry.path().is_file())
        .filter_map(|entry| entry.file_name().into_string().ok())
        .collect();
    names.sort();
    Ok(names)
}

/// The entry headers in the library, `=== <name>` each.
fn entry_headers(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(|line| line.strip_prefix("=== "))
        .map(|name| format!("=== {name}"))
        .collect()
}

pub fn run(args: &[String]) -> i32 {
    let mode = args.first().map(String::as_str);
    if !matches!(mode, Some("--vocab") | Some("--splits") | Some("--check")) {
        eprintln!("{USAGE}");
        return 2;
    }
    let text = match std::fs::read_to_string(LIBRARY) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("corpus: cannot read {LIBRARY}: {error}");
            return 1;
        }
    };
    let names = names_in(&text);
    let all = names.all();
    if mode == Some("--check") {
        let carried = match std::fs::read_to_string(NAMES) {
            Ok(text) => text,
            Err(error) => {
                eprintln!("corpus: cannot read {NAMES}: {error}");
                return 1;
            }
        };
        let mut produced = String::new();
        for name in &all {
            produced.push_str(name);
            produced.push('\n');
        }
        if produced == carried {
            println!("corpus: {NAMES} is what the library derives - {} names", all.len());
            return 0;
        }
        let carried_names: Vec<&str> = carried.lines().filter(|l| !l.is_empty()).collect();
        let added: Vec<&String> = all.iter().filter(|n| !carried_names.contains(&n.as_str())).collect();
        let gone: Vec<&&str> = carried_names.iter().filter(|n| !all.iter().any(|m| m == *n)).collect();
        eprintln!("corpus: {NAMES} is not what the library derives - {} carried, {} derived", carried_names.len(), all.len());
        if !added.is_empty() {
            eprintln!("corpus: the library has these names and the file does not: {}", added.iter().map(|n| n.as_str()).collect::<Vec<_>>().join(", "));
        }
        if !gone.is_empty() {
            eprintln!("corpus: the file has these names and the library does not: {}", gone.iter().map(|n| **n).collect::<Vec<_>>().join(", "));
        }
        eprintln!("corpus: regenerate it with `cargo xtask corpus --vocab` once the vocabulary is settled");
        return 1;
    }
    if mode == Some("--splits") {
        let books = match book_names() {
            Ok(books) => books,
            Err(error) => {
                eprintln!("corpus: {error}");
                return 1;
            }
        };
        let entries = entry_headers(&text);
        let splits = splits(&books, &entries);
        println!(
            "corpus: books {} = {} train + {} held; entries {} = {} train + {} held",
            books.len(), splits.books_train.len(), splits.books_held.len(),
            entries.len(), splits.entries_train.len(), splits.entries_held.len()
        );
        for name in &splits.books_held {
            println!("held book: {name}");
        }
        for name in &splits.entries_held {
            println!("held entry: {name}");
        }
        return 0;
    }
    println!(
        "corpus: vocab {} = 256 bytes + {} names (cited {}, tactics {}, predicates {}, functions {})",
        256 + all.len(),
        all.len(),
        names.cited.len(),
        names.tactics.len(),
        names.predicates.len(),
        names.functions.len()
    );
    for name in &all {
        println!("{name}");
    }
    0
}
