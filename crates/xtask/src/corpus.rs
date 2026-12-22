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
const BUILD_JSON: &str = "crates/rutrix/data/new/build.json";
const USAGE: &str = "usage: cargo xtask corpus --vocab|--splits|--check|--encode <file>|--ids <in> <out>|--leak <books-dir>";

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

/// One number out of `build.json`, which the builder writes and this reads without a dependency:
/// the file is one object of `"key": number` pairs, and a parser would be more code than the thing
/// it parses.
fn json_number(text: &str, key: &str) -> Option<usize> {
    let needle = format!("\"{key}\"");
    let at = text.find(&needle)? + needle.len();
    let rest = &text[at..];
    let colon = rest.find(':')?;
    let digits: String = rest[colon + 1..]
        .chars()
        .skip_while(|c| c.is_whitespace())
        .take_while(|c| c.is_ascii_digit())
        .collect();
    digits.parse().ok()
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

/// The goal line of one entry.
fn goal_line(text: &str, name: &str) -> Option<String> {
    let header = format!("=== {name}");
    let mut inside = false;
    for line in text.lines() {
        if line.trim_end() == header {
            inside = true;
            continue;
        }
        if inside {
            if line.starts_with("===") {
                return None;
            }
            if let Some(goal) = line.strip_prefix("goal:") {
                return Some(goal.trim().to_string());
            }
        }
    }
    None
}

/// Whitespace collapsed, so a line break in a book does not hide a leak.
fn normalise(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The entry headers in the library, `=== <name>` each.
fn entry_headers(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(|line| line.strip_prefix("=== "))
        .map(|name| format!("=== {name}"))
        .collect()
}

/// The corpus tokeniser: the longest name that starts here, else the byte.
///
/// This is the builder's tokeniser and not `tok.rs`'s. `tok.rs` is BPE over a merge table built
/// from a GGUF; this one swallows a library name whole, which is why the vocabulary is bytes
/// followed by names and why a name's id is `256 + its position`.
///
/// The reference is `train tokenize` in Rust and not the Python: the Python clamped every id above
/// 255 to 63, so the first corpus it wrote had every name replaced by `?`. Those files were never
/// trained on, and the clamp is not reproduced here.
pub struct Vocabulary {
    /// Names in id order: `names[0]` is id 256.
    pub names: Vec<String>,
    /// Names by their first byte, longest first, so the match at a position is the first that fits.
    by_first: Vec<(u8, Vec<String>)>,
}

impl Vocabulary {
    pub fn new(names: Vec<String>) -> Vocabulary {
        let mut by_first: Vec<(u8, Vec<String>)> = Vec::new();
        for name in &names {
            let Some(first) = name.as_bytes().first().copied() else { continue };
            match by_first.iter_mut().find(|(byte, _)| *byte == first) {
                Some((_, list)) => list.push(name.clone()),
                None => by_first.push((first, vec![name.clone()])),
            }
        }
        for (_, list) in &mut by_first {
            list.sort_by(|a, b| b.len().cmp(&a.len()).then(a.cmp(b)));
        }
        Vocabulary { names, by_first }
    }

    /// The id of a name, if the vocabulary has it.
    pub fn id_of(&self, name: &str) -> Option<u32> {
        self.names.iter().position(|n| n == name).map(|at| 256 + at as u32)
    }

    /// The ids for a text: a name whole where one starts here, the byte otherwise.
    pub fn encode(&self, text: &str) -> Vec<u32> {
        let bytes = text.as_bytes();
        let mut out = Vec::with_capacity(bytes.len());
        let mut at = 0;
        while at < bytes.len() {
            let mut matched = None;
            if let Some((_, candidates)) = self.by_first.iter().find(|(byte, _)| *byte == bytes[at]) {
                for name in candidates {
                    if bytes[at..].starts_with(name.as_bytes()) {
                        matched = Some(name.as_str());
                        break;
                    }
                }
            }
            match matched {
                Some(name) => {
                    out.push(self.id_of(name).expect("a name the matcher found is in the vocabulary"));
                    at += name.len();
                }
                None => {
                    out.push(bytes[at] as u32);
                    at += 1;
                }
            }
        }
        out
    }
}

pub fn run(args: &[String]) -> i32 {
    let mode = args.first().map(String::as_str);
    if !matches!(
        mode,
        Some("--vocab") | Some("--splits") | Some("--check") | Some("--encode") | Some("--ids") | Some("--leak")
    ) {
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
        // Two questions, and they are not the same question. A names file that disagrees with the
        // vocabulary recorded beside it in `build.json` is an internal inconsistency and nothing
        // legitimate produces it. The library having grown past the file is a decision with a date
        // on it - see `gates/corpus.tsv` - because a vocabulary that changes mid-run makes the
        // checkpoint unusable and every number measured before it incomparable.
        let carried = match std::fs::read_to_string(NAMES) {
            Ok(text) => text,
            Err(error) => {
                eprintln!("corpus: cannot read {NAMES}: {error}");
                return 1;
            }
        };
        let build = std::fs::read_to_string(BUILD_JSON).unwrap_or_default();
        let recorded = json_number(&build, "names");
        let recorded_vocab = json_number(&build, "vocab");
        let carried_names: Vec<&str> = carried.lines().filter(|l| !l.is_empty()).collect();
        if let Some(recorded) = recorded {
            if recorded != carried_names.len() {
                eprintln!(
                    "corpus: {NAMES} carries {} names and {BUILD_JSON} records {recorded}: nothing legitimate produces that, and the two files describe the same build",
                    carried_names.len()
                );
                return 1;
            }
        }
        let added: Vec<&String> = all.iter().filter(|n| !carried_names.contains(&n.as_str())).collect();
        let gone: Vec<&&str> = carried_names.iter().filter(|n| !all.iter().any(|m| m == *n)).collect();
        if !gone.is_empty() {
            eprintln!(
                "corpus: the file has these names and the library does not: {} - a name the library dropped is a vocabulary that moved, which is a rebuild and not a warning",
                gone.iter().map(|n| **n).collect::<Vec<_>>().join(", ")
            );
            return 1;
        }
        if added.is_empty() {
            println!(
                "corpus: {NAMES} is what the library derives - {} names, vocabulary {}",
                carried_names.len(),
                recorded_vocab.unwrap_or(256 + carried_names.len())
            );
            return 0;
        }
        println!(
            "corpus: {} carries {} names and the library derives {}; the pin in `gates/corpus.tsv` holds the file at the vocabulary of the run that produced the corpus, and the next rebuild picks up: {}",
            NAMES,
            carried_names.len(),
            all.len(),
            added.iter().map(|n| n.as_str()).collect::<Vec<_>>().join(", ")
        );
        return 0;
    }
    if mode == Some("--encode") {
        let Some(path) = args.get(1) else {
            eprintln!("corpus: --encode needs a file; {USAGE}");
            return 2;
        };
        let text = match std::fs::read_to_string(path) {
            Ok(text) => text,
            Err(error) => {
                eprintln!("corpus: cannot read {path}: {error}");
                return 1;
            }
        };
        let vocabulary = Vocabulary::new(all);
        let ids = vocabulary.encode(&text);
        let named = ids.iter().filter(|id| **id >= 256).count();
        let byte_question_mark = ids.iter().filter(|id| **id == 63).count();
        let highest = ids.iter().copied().max().unwrap_or(0);
        println!(
            "corpus: {path} {} ids; {} at or above 256 ({:.2}%); {} equal 63; highest {highest}",
            ids.len(),
            named,
            named as f64 * 100.0 / ids.len().max(1) as f64,
            byte_question_mark
        );
        return 0;
    }
    if mode == Some("--ids") {
        // `--ids <in> <out>`: one text in, its ids out as u32 little-endian.
        let (Some(input), Some(output)) = (args.get(1), args.get(2)) else {
            eprintln!("corpus: --ids needs an input and an output; {USAGE}");
            return 2;
        };
        let text = match std::fs::read_to_string(input) {
            Ok(text) => text,
            Err(error) => {
                eprintln!("corpus: cannot read {input}: {error}");
                return 1;
            }
        };
        let ids = Vocabulary::new(all).encode(&text);
        let mut bytes = Vec::with_capacity(ids.len() * 4);
        for id in &ids {
            bytes.extend_from_slice(&id.to_le_bytes());
        }
        if let Err(error) = std::fs::write(output, &bytes) {
            eprintln!("corpus: cannot write {output}: {error}");
            return 1;
        }
        println!("corpus: {output} holds {} ids, {} bytes, little-endian u32", ids.len(), bytes.len());
        return 0;
    }
    if mode == Some("--leak") {
        // The held-out entries against the training books: a held-out goal line that appears
        // verbatim in a book is a held-out number that is not held out.
        let Some(dir) = args.get(1) else {
            eprintln!("corpus: --leak needs a books directory; {USAGE}");
            return 2;
        };
        let books = match std::fs::read_dir(dir) {
            Ok(entries) => entries
                .flatten()
                .filter(|entry| entry.path().is_file())
                .filter_map(|entry| entry.file_name().into_string().ok())
                .collect::<Vec<_>>(),
            Err(error) => {
                eprintln!("corpus: cannot read {dir}: {error}");
                return 1;
            }
        };
        let mut names: Vec<String> = books.clone();
        names.sort();
        let entries = entry_headers(&text);
        let splits = splits(&names, &entries);
        let mut corpus = String::new();
        for book in &splits.books_train {
            match std::fs::read_to_string(format!("{dir}/{book}")) {
                Ok(text) => {
                    corpus.push(' ');
                    corpus.push_str(&normalise(&text));
                }
                Err(error) => {
                    eprintln!("corpus: cannot read {dir}/{book}: {error}");
                    return 1;
                }
            }
        }
        let mut checked = 0;
        let mut leaked = Vec::new();
        for held in &splits.entries_held {
            let name = held.trim_start_matches("=== ");
            let Some(goal) = goal_line(&text, name) else { continue };
            let goal = normalise(&goal);
            if goal.len() <= 20 {
                continue;
            }
            checked += 1;
            if corpus.contains(&goal) {
                leaked.push(goal);
            }
        }
        println!(
            "corpus: {} held-out goal lines checked against {} training books; {} appear verbatim",
            checked,
            splits.books_train.len(),
            leaked.len()
        );
        for line in leaked.iter().take(5) {
            println!("leak: {line}");
        }
        return if leaked.is_empty() { 0 } else { 1 };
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
