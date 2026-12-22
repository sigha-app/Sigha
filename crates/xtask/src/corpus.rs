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
pub(crate) const BUILD_JSON: &str = "crates/rutrix/data/new/build.json";
/// The merge table the ids are built with: the run's, and named in `build.json`.
const MERGES: &str = "crates/rutrix/data/new/mixture.hex";
const USAGE: &str = "usage: cargo xtask corpus --vocab|--splits|--check|--encode <file>|--ids <in> <out>|--mix <books.ids> <proofs.ids> <repeat> <block> <out> <seed>|--leak <books-dir>";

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
/// The numbers the tree derives from `library.proofs`, in the order `build.json`
/// states them.
///
/// The book half is not here: `books_train`, `book_tokens`, `proof_share` and `leaks`
/// need the books, which this tree does not carry, so a check that read them would
/// either skip them silently or fail on a file it cannot judge.
fn derived(
    names: usize,
    merges: usize,
    vocab: usize,
    blocks: usize,
    train: usize,
    held: usize,
    proof_tokens: usize,
) -> Vec<(&'static str, usize)> {
    vec![
        ("entries", blocks),
        ("entries_train", train),
        ("entries_held", held),
        ("names", names),
        ("merges", merges),
        ("vocab", vocab),
        ("max_id", vocab - 1),
        ("proof_tokens", proof_tokens),
    ]
}

/// `build.json`, in the format the builder wrote it: one object, one number a line,
/// one space of indent, and no newline after the closing brace.
fn build_json(fields: &[(&str, usize)]) -> String {
    let mut out = String::from("{\n");
    for (at, (key, value)) in fields.iter().enumerate() {
        out.push_str(&format!(" \"{key}\": {value}"));
        if at + 1 < fields.len() {
            out.push(',');
        }
        out.push('\n');
    }
    out.push('}');
    out
}

/// The keys a `build.json` states, in the order it states them.
pub(crate) fn json_keys(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find('"') {
        let after = &rest[at + 1..];
        let Some(end) = after.find('"') else { break };
        let key = &after[..end];
        if after[end + 1..].trim_start().starts_with(':') {
            out.push(key.to_string());
        }
        rest = &after[end + 1..];
    }
    out
}

pub(crate) fn json_number(text: &str, key: &str) -> Option<usize> {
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
    /// Bytes to id: the merges and the names no merge already spells, numbered from
    /// 256; the 256 bytes below them are the ids 0..=255.
    table: std::collections::HashMap<Vec<u8>, u32>,
    /// The longest key, so a scan at a position knows how far to look back.
    max_len: usize,
}

impl Vocabulary {
    /// The vocabulary of a merge table and the names, numbered the way the trainer
    /// numbers it.
    pub fn new(merges: &str, names: &[String]) -> Result<Vocabulary, String> {
        let text = std::fs::read_to_string(merges)
            .map_err(|error| format!("cannot read {merges}: {error}"))?;
        Ok(Vocabulary::from_table(&text, names))
    }

    /// The same, from the table's text rather than its path.
    ///
    /// This is the trainer's rule and not a second opinion about it: a merge takes the
    /// next id, a name takes the next id unless its bytes are already a key, and the
    /// counter is the vocabulary. The two used to disagree - `train tokenize` counted a
    /// colliding name and reported 2756 for a table whose run says 2726 - and an id
    /// shifted by one is a different token to the model trained on it.
    pub fn from_table(text: &str, names: &[String]) -> Vocabulary {
        let mut table: std::collections::HashMap<Vec<u8>, u32> = std::collections::HashMap::new();
        let mut next: u32 = 256;
        for line in text.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#')) {
            let Some(bytes) = unhex(line) else { continue };
            if let std::collections::hash_map::Entry::Vacant(slot) = table.entry(bytes) {
                slot.insert(next);
                next += 1;
            }
        }
        for name in names {
            if let std::collections::hash_map::Entry::Vacant(slot) = table.entry(name.as_bytes().to_vec()) {
                slot.insert(next);
                next += 1;
            }
        }
        let max_len = table.keys().map(Vec::len).max().unwrap_or(1);
        Vocabulary { table, max_len }
    }

    /// The vocabulary's size: the counter the table ended on.
    pub fn len(&self) -> usize {
        256 + self.table.len()
    }

    /// The ids for a text: the longest key that starts here, else the byte.
    ///
    /// The scan `train tokenize` runs. The two agree because it is one rule and not two
    /// implementations of it: longest match, and not rank-ordered BPE - measured on
    /// held-out books the two give the same tokens per word, so the cheaper scan is what
    /// the corpus is built with.
    pub fn encode(&self, text: &str) -> Vec<u32> {
        let data = text.as_bytes();
        let mut out: Vec<u32> = Vec::with_capacity(data.len() / 2);
        let mut at = 0usize;
        while at < data.len() {
            let mut taken = 0usize;
            let mut id = data[at] as u32;
            let hi = self.max_len.min(data.len() - at);
            for len in (2..=hi).rev() {
                if let Some(hit) = self.table.get(&data[at..at + len]) {
                    taken = len;
                    id = *hit;
                    break;
                }
            }
            out.push(id);
            at += taken.max(1);
        }
        out
    }
}

/// One library entry, as the corpus builder reads it.
struct Entry {
    name: String,
    goal: Option<String>,
    steps: Vec<String>,
}

/// The entries of `library.proofs`, in the order the file has them.
///
/// The parser is the Python builder's and not a general one: a `=== ` line starts an
/// entry, a `goal:` line sets its goal (the last one wins, as it did there), and an
/// indented non-empty line is a step. Everything else - `state:`, `script`,
/// `source:`, `why:`, `layer:` - is not part of the block the corpus carries.
fn entries(text: &str) -> Vec<Entry> {
    let mut out: Vec<Entry> = Vec::new();
    for line in text.split('\n') {
        if let Some(rest) = line.strip_prefix("=== ") {
            out.push(Entry {
                name: rest.trim().to_string(),
                goal: None,
                steps: Vec::new(),
            });
        } else if let Some(entry) = out.last_mut() {
            if let Some(goal) = line.strip_prefix("goal:") {
                entry.goal = Some(goal.trim().to_string());
            } else if line.starts_with("  ") && !line.trim().is_empty() {
                entry.steps.push(line.trim().to_string());
            }
        }
    }
    out
}

/// The proof blocks the corpus carries: `=== name`, the goal, each step marked `> `,
/// and `<closed>`.
///
/// An entry with no goal or no step is not in the corpus and not in the count: a block
/// is a goal and the steps that closed it, and one without either says nothing to
/// train on.
fn proof_blocks(text: &str) -> Vec<String> {
    entries(text)
        .iter()
        .filter(|entry| entry.goal.is_some() && !entry.steps.is_empty())
        .map(|entry| {
            let mut block = format!(
                "=== {}\ngoal: {}\n",
                entry.name,
                entry.goal.as_deref().unwrap_or("")
            );
            for step in &entry.steps {
                block.push_str("> ");
                block.push_str(step);
                block.push('\n');
            }
            block.push_str("<closed>\n");
            block
        })
        .collect()
}

/// The blocks split the way the builder splits them: by the sha256 of the block's own
/// first line - `=== name` - with the tail held out.
fn split_blocks(blocks: Vec<String>, held: usize) -> (Vec<String>, Vec<String>) {
    let mut keyed: Vec<(String, String)> = blocks
        .into_iter()
        .map(|block| {
            let first = block.lines().next().unwrap_or("").to_string();
            (hex(&rutrix_hash::sha2::sha256(first.as_bytes())), block)
        })
        .collect();
    keyed.sort();
    let items: Vec<String> = keyed.into_iter().map(|(_, block)| block).collect();
    let at = items.len().saturating_sub(held);
    (items[..at].to_vec(), items[at..].to_vec())
}

/// The tokens in a text: one per byte, and one per name the vocabulary swallows whole.
///
/// That is exactly the number of ids `encode` writes - a name replaces its own length
/// in bytes with one id - so the count is the ids' length and not a second walk of the
/// text that could disagree with the first.
fn tok_count(vocabulary: &Vocabulary, text: &str) -> usize {
    vocabulary.encode(text).len()
}

/// The names the vocabulary is built from: the four scanners' names and the entry
/// names, once each.
///
/// An entry name is `=== <name>` in the library and is not one of the four scanners'
/// - it is the name of a proof, not of a tactic or a predicate - but the tokeniser
/// carries it, so the union is what the ids are numbered over.
fn vocabulary_names(text: &str, all: &[String]) -> Vec<String> {
    let mut out: Vec<String> = all.to_vec();
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("=== ") {
            out.push(name.trim().to_string());
        }
    }
    out.sort();
    out.dedup();
    out
}

/// A hex line as bytes, or `None` when it is not hex.
fn unhex(line: &str) -> Option<Vec<u8>> {
    if line.len() % 2 != 0 || !line.chars().all(|c| c.is_ascii_hexdigit()) {
        return None;
    }
    let mut out = Vec::with_capacity(line.len() / 2);
    for at in (0..line.len()).step_by(2) {
        out.push(u8::from_str_radix(&line[at..at + 2], 16).ok()?);
    }
    Some(out)
}

/// The merges a table holds, as the number of distinct byte sequences in it.
fn merge_count(table: &str) -> Result<usize, String> {
    let text = std::fs::read_to_string(table)
        .map_err(|error| format!("cannot read {table}: {error}"))?;
    let mut seen: std::collections::HashSet<Vec<u8>> = std::collections::HashSet::new();
    for line in text.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#')) {
        if let Some(bytes) = unhex(line) {
            seen.insert(bytes);
        }
    }
    Ok(seen.len())
}

/// The sha256 of a byte string, as the builder prints it beside each file it writes.
fn digest(bytes: &[u8]) -> String {
    hex(&rutrix_hash::sha2::sha256(bytes))
}

/// The held-out goal lines that appear verbatim in the training books.
///
/// A held-out goal line a book carries is a held-out number that is not held out, and
/// a goal of twenty characters or fewer is not counted: a short goal appears in a book
/// by accident and says nothing about leakage.
fn leaked_goals(
    text: &str,
    dir: &str,
    books_train: &[String],
    held: &[String],
) -> Result<(usize, Vec<String>), String> {
    let mut corpus = String::new();
    for book in books_train {
        let book_text = std::fs::read_to_string(format!("{dir}/{book}"))
            .map_err(|error| format!("cannot read {dir}/{book}: {error}"))?;
        corpus.push(' ');
        corpus.push_str(&normalise(&book_text));
    }
    let mut checked = 0;
    let mut leaked = Vec::new();
    for block in held {
        let name = block
            .lines()
            .next()
            .unwrap_or("")
            .trim_start_matches("=== ");
        let Some(goal) = goal_line(text, name) else { continue };
        let goal = normalise(&goal);
        if goal.len() <= 20 {
            continue;
        }
        checked += 1;
        if corpus.contains(&goal) {
            leaked.push(goal);
        }
    }
    Ok((checked, leaked))
}

/// The generator the mix draws from: xorshift64, seeded, so the order is a function of the
/// seed and of nothing else.
fn xorshift(seed: u64) -> impl FnMut() -> u64 {
    let mut state = seed | 1;
    move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    }
}

/// Fisher-Yates over a u64 stream. `Rng::f32` is in [0,1) and `as usize` of it is always
/// zero, which turns this into a rotation by one: the trainer had exactly that, so the loop
/// is written once here and called from everywhere in this file.
fn shuffle_with(v: &mut [usize], next: &mut impl FnMut() -> u64) {
    for i in (1..v.len()).rev() {
        let j = (next() as usize) % (i + 1);
        v.swap(i, j);
    }
}

pub fn run(args: &[String]) -> i32 {
    let mode = args.first().map(String::as_str);
    if !matches!(
        mode,
        Some("--vocab") | Some("--splits") | Some("--check") | Some("--encode") | Some("--ids") | Some("--mix") | Some("--leak") | Some("--render")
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
        // One question, and it is about the pin: does `build.json` state what this tree
        // derives? The file said 606 corpus entries and 177 names against a tree with 628
        // and 181 for as long as nobody compared the two, which is the failure this check
        // is for - a pin that describes a state the repository does not have is worse than
        // no pin, because it reads as a measurement.
        //
        // A field the tree cannot derive - the book half, which needs the books - is named
        // and not counted: a check that passes on data it does not have is the shape this
        // tree refuses elsewhere.
        let build = match std::fs::read_to_string(BUILD_JSON) {
            Ok(text) => text,
            Err(error) => {
                eprintln!("corpus: cannot read {BUILD_JSON}: {error}");
                return 1;
            }
        };
        let carried = match std::fs::read_to_string(NAMES) {
            Ok(text) => text,
            Err(error) => {
                eprintln!("corpus: cannot read {NAMES}: {error}");
                return 1;
            }
        };
        let carried_names: Vec<&str> = carried.lines().filter(|l| !l.is_empty()).collect();
        let union = vocabulary_names(&text, &all);
        let table = MERGES;
        let vocabulary = match Vocabulary::new(table, &union) {
            Ok(vocabulary) => vocabulary,
            Err(error) => {
                eprintln!("corpus: {error}");
                return 1;
            }
        };
        let merges = match merge_count(table) {
            Ok(count) => count,
            Err(error) => {
                eprintln!("corpus: {error}");
                return 1;
            }
        };
        let vocab = vocabulary.len();
        let blocks = proof_blocks(&text);
        let (train, held) = split_blocks(blocks.clone(), 44);
        let proof_tokens: usize = train.iter().map(|block| tok_count(&vocabulary, block)).sum();
        let fields = derived(union.len(), merges, vocab, blocks.len(), train.len(), held.len(), proof_tokens);
        let mut failures: Vec<String> = Vec::new();
        for (key, value) in &fields {
            match json_number(&build, key) {
                None => failures.push(format!(
                    "`{key}` is not in {BUILD_JSON}, and the tree derives {value}"
                )),
                Some(recorded) if recorded != *value => failures.push(format!(
                    "`{key}`: {BUILD_JSON} says {recorded}, the tree derives {value}"
                )),
                Some(_) => {}
            }
        }
        if carried_names.len() != union.len() {
            failures.push(format!(
                "{NAMES} carries {} names and the library derives {}",
                carried_names.len(),
                union.len()
            ));
        }
        let added: Vec<&String> = union.iter().filter(|n| !carried_names.contains(&n.as_str())).collect();
        if !added.is_empty() {
            failures.push(format!(
                "{NAMES} does not carry {} name(s) the library derives: {}",
                added.len(),
                added.iter().map(|n| n.as_str()).collect::<Vec<_>>().join(", ")
            ));
        }
        let gone: Vec<&&str> = carried_names.iter().filter(|n| !union.iter().any(|m| m == *n)).collect();
        if !gone.is_empty() {
            failures.push(format!(
                "{NAMES} carries {} name(s) the library does not: {}",
                gone.len(),
                gone.iter().map(|n| **n).collect::<Vec<_>>().join(", ")
            ));
        }
        let derived_keys: Vec<&str> = fields.iter().map(|(key, _)| *key).collect();
        let unchecked: Vec<String> = json_keys(&build)
            .into_iter()
            .filter(|key| !derived_keys.contains(&key.as_str()))
            .collect();
        if !failures.is_empty() {
            for failure in &failures {
                eprintln!("corpus: {failure}");
            }
            eprintln!(
                "corpus: {} failure(s) between the pin and the tree; the pin is written by `cargo xtask corpus --render <dir>` and moved by hand, with the reason on its row in `gates/corpus.tsv`",
                failures.len()
            );
            return 1;
        }
        if !unchecked.is_empty() {
            println!(
                "corpus: {BUILD_JSON} also states {}; this check does not compare them, because the books are not in the tree",
                unchecked.join(", ")
            );
        }
        println!(
            "corpus: {BUILD_JSON} and {NAMES} state what the tree derives - {} names, {} merges, vocabulary {}, {} corpus entries, {} train and {} held, {} proof tokens",
            union.len(),
            merges,
            vocab,
            blocks.len(),
            train.len(),
            held.len(),
            proof_tokens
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
        let union = vocabulary_names(&text, &all);
        let vocabulary = match Vocabulary::new(MERGES, &union) {
            Ok(vocabulary) => vocabulary,
            Err(error) => {
                eprintln!("corpus: {error}");
                return 1;
            }
        };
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
    if mode == Some("--mix") {
        // `--mix <books.ids> <proofs.ids> <repeat> <block> <out> <seed>`: the training stream
        // with the proof block spread through it, and a held-out slice drawn from the whole
        // stream instead of from its tail.
        //
        // The stream used to be the books and then the proofs twelve times, which put every
        // proof in the last 8% of the file. A model trained on that learns the books and
        // meets the proofs last; the validation slice, taken as the last 5%, was therefore a
        // measurement of the proof block alone, and it read worse than uniform while the
        // training loss fell - the two were not describing the same distribution.
        //
        // Both halves are cut into fixed-size blocks, so a block carries the same number of
        // tokens wherever it lands. The held-out slice is a seeded sample of blocks taken
        // from each class at the same rate, so the validation distribution is the training
        // distribution by construction, and it is written at the end of the stream because
        // the trainer's own split takes the tail. Everything is a function of the seed: the
        // same two halves and the same seed rebuild the same bytes, or the numbers measured
        // on them cannot be rebuilt either.
        let (Some(books_path), Some(proofs_path), Some(repeat), Some(block), Some(out_path), Some(seed)) = (
            args.get(1),
            args.get(2),
            args.get(3).and_then(|v| v.parse::<usize>().ok()),
            args.get(4).and_then(|v| v.parse::<usize>().ok()),
            args.get(5),
            args.get(6).and_then(|v| v.parse::<u64>().ok()),
        ) else {
            eprintln!("corpus: --mix needs <books.ids> <proofs.ids> <repeat> <block> <out> <seed>; {USAGE}");
            return 2;
        };
        let read = |path: &str| match std::fs::read(path) {
            Ok(bytes) => bytes,
            Err(error) => {
                eprintln!("corpus: cannot read {path}: {error}");
                std::process::exit(1);
            }
        };
        let books = read(books_path);
        let proofs = read(proofs_path);
        if books.len() % 4 != 0 || proofs.len() % 4 != 0 {
            eprintln!("corpus: a stream that is not a whole number of u32 is not an ids file");
            return 1;
        }
        let mut proof_stream = Vec::with_capacity(proofs.len() * repeat);
        for _ in 0..repeat {
            proof_stream.extend_from_slice(&proofs);
        }
        let cut = |bytes: &[u8], block: usize| -> Vec<Vec<u8>> {
            let step = block * 4;
            bytes.chunks(step).map(|c| c.to_vec()).collect()
        };
        let book_blocks = cut(&books, block);
        let proof_blocks = cut(&proof_stream, block);
        // A seeded permutation of the block indices, so the order is a function of the seed
        // and not of the order the two halves happen to be in.
        let mut next = xorshift(seed);
        // The held-out slice: the same fraction of each class, so its class mix is the
        // stream's class mix.
        let total_blocks = book_blocks.len() + proof_blocks.len();
        let held = total_blocks / 20;
        let book_held = (held as f64 * book_blocks.len() as f64 / total_blocks as f64).round() as usize;
        let proof_held = held.saturating_sub(book_held).min(proof_blocks.len());
        let mut book_order: Vec<usize> = (0..book_blocks.len()).collect();
        let mut proof_order: Vec<usize> = (0..proof_blocks.len()).collect();
        shuffle_with(&mut book_order, &mut next);
        shuffle_with(&mut proof_order, &mut next);
        let (book_val, book_train) = book_order.split_at(book_held.min(book_order.len()));
        let (proof_val, proof_train) = proof_order.split_at(proof_held);
        let mut train_blocks: Vec<Vec<u8>> = Vec::with_capacity(total_blocks - held);
        for &i in book_train {
            train_blocks.push(book_blocks[i].clone());
        }
        for &i in proof_train {
            train_blocks.push(proof_blocks[i].clone());
        }
        // The training blocks in a seeded order, then the held-out blocks: the trainer takes
        // its validation from the tail of the file, so the tail is exactly the held-out slice.
        let mut order: Vec<usize> = (0..train_blocks.len()).collect();
        shuffle_with(&mut order, &mut next);
        let mut out: Vec<u8> = Vec::with_capacity(books.len() + proof_stream.len());
        for &i in &order {
            out.extend_from_slice(&train_blocks[i]);
        }
        let mut val: Vec<u8> = Vec::new();
        let mut val_order: Vec<(bool, usize)> = Vec::new();
        for &i in book_val {
            val_order.push((false, i));
        }
        for &i in proof_val {
            val_order.push((true, i));
        }
        let mut val_index: Vec<usize> = (0..val_order.len()).collect();
        shuffle_with(&mut val_index, &mut next);
        for k in &val_index {
            let (is_proof, i) = val_order[*k];
            val.extend_from_slice(if is_proof { &proof_blocks[i] } else { &book_blocks[i] });
        }
        // The trainer takes its validation as the last 5% of the file, so the held-out slice
        // has to start exactly where that split starts. A block boundary does not land on the
        // 95% mark, so the slice is trimmed at the front by the difference: a few thousand
        // tokens of a block that would otherwise be counted as validation and never trained
        // on. Without this the split and the slice disagree by a block and the validation is
        // not the slice that was drawn.
        let total_all = (out.len() + val.len()) / 4;
        let boundary = total_all * 95 / 100;
        let want = total_all - boundary;
        if val.len() / 4 > want {
            let drop = (val.len() / 4 - want) * 4;
            val.drain(..drop);
        } else if val.len() / 4 < want {
            // The other side of the same boundary: the slice is short, so the tokens between
            // it and the 95% mark move from the training stream into the validation.
            let need = (want - val.len() / 4) * 4;
            let at = out.len() - need;
            let mut moved: Vec<u8> = out.split_off(at);
            moved.extend_from_slice(&val);
            val = moved;
        }
        out.extend_from_slice(&val);
        if let Err(error) = std::fs::write(out_path, &out) {
            eprintln!("corpus: cannot write {out_path}: {error}");
            return 1;
        }
        let total = out.len() / 4;
        let val_tokens = val.len() / 4;
        let proof_tokens: usize = proof_blocks.iter().map(|b| b.len() / 4).sum();
        println!(
            "corpus: {out_path} {total} tokens ({} bytes), blocks {block} tokens: books {} blocks + proofs {} blocks x{repeat}, held out {} blocks = {val_tokens} tokens ({:.4} of the stream, books {} / proofs {}), proof share of the stream {:.6}, seed {seed}, sha256 {}",
            out.len(),
            book_blocks.len(),
            proof_blocks.len(),
            val_order.len(),
            val_tokens as f64 / total as f64,
            book_held,
            proof_held,
            // `proof_tokens` already counts the repeated stream: multiplying by `repeat`
            // again read 0.968 where the truth is 0.081.
            proof_tokens as f64 / total as f64,
            hex(&rutrix_hash::sha2::sha256(&out))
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
        let union = vocabulary_names(&text, &all);
        let vocabulary = match Vocabulary::new(MERGES, &union) {
            Ok(vocabulary) => vocabulary,
            Err(error) => {
                eprintln!("corpus: {error}");
                return 1;
            }
        };
        let ids = vocabulary.encode(&text);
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
    if mode == Some("--render") {
        // `--render <out-dir> [<books-dir>]`: the corpus, from the library and the books.
        //
        // The library half is the whole of `names.txt`, `proofs.txt`, `proofs.ids` and
        // the counts in `build.json` that are about the proofs. The book half needs the
        // books, which this tree does not carry - `download.sh` fetches them - so
        // `build.json` is written only when they are here, and the command says so when
        // they are not rather than writing a file with the book numbers missing.
        //
        // `proofs.txt` is written beside the ids so a hash can be checked against the
        // thing it is a hash of: the ids are the corpus, and the text is what they were
        // taken from.
        let Some(out) = args.get(1) else {
            eprintln!("corpus: --render needs an output directory; {USAGE}");
            return 2;
        };
        if let Err(error) = std::fs::create_dir_all(out) {
            eprintln!("corpus: cannot create {out}: {error}");
            return 1;
        }
        let union = vocabulary_names(&text, &all);
        let table = MERGES;
        let vocabulary = match Vocabulary::new(table, &union) {
            Ok(vocabulary) => vocabulary,
            Err(error) => {
                eprintln!("corpus: {error}");
                return 1;
            }
        };
        let merges = match merge_count(table) {
            Ok(count) => count,
            Err(error) => {
                eprintln!("corpus: {error}");
                return 1;
            }
        };
        let vocab = vocabulary.len();
        let blocks = proof_blocks(&text);
        let (train, held) = split_blocks(blocks.clone(), 44);
        let carried: String = train.concat();
        let proof_tokens: usize = train.iter().map(|block| tok_count(&vocabulary, block)).sum();
        let mut ids: Vec<u32> = Vec::new();
        for block in &train {
            ids.extend(vocabulary.encode(block));
        }
        let mut id_bytes = Vec::with_capacity(ids.len() * 4);
        for id in &ids {
            id_bytes.extend_from_slice(&id.to_le_bytes());
        }
        let names_file = format!("{}\n", union.join("\n"));
        let written: [(&str, Vec<u8>); 3] = [
            ("names.txt", names_file.into_bytes()),
            ("proofs.txt", carried.clone().into_bytes()),
            ("proofs.ids", id_bytes),
        ];
        for (name, bytes) in &written {
            let path = format!("{out}/{name}");
            if let Err(error) = std::fs::write(&path, bytes) {
                eprintln!("corpus: cannot write {path}: {error}");
                return 1;
            }
            if *name == "proofs.ids" {
                println!(
                    "corpus: {path} {} bytes, {} ids, sha256 {}",
                    bytes.len(),
                    ids.len(),
                    digest(bytes)
                );
            } else {
                println!("corpus: {path} {} bytes, sha256 {}", bytes.len(), digest(bytes));
            }
        }
        println!(
            "corpus: {} entries, {} in the corpus, {} train and {} held; {proof_tokens} proof tokens",
            entries(&text).len(),
            blocks.len(),
            train.len(),
            held.len()
        );
        let fields = derived(union.len(), merges, vocab, blocks.len(), train.len(), held.len(), proof_tokens);
        let build = build_json(&fields);
        let path = format!("{out}/build.json");
        if let Err(error) = std::fs::write(&path, build.as_bytes()) {
            eprintln!("corpus: cannot write {path}: {error}");
            return 1;
        }
        println!("corpus: {path} sha256 {}", digest(build.as_bytes()));
        let Some(dir) = args.get(2) else {
            println!(
                "corpus: no books directory, so the book half is not measured: `books_train`, `book_tokens` and `leaks` are not in {BUILD_JSON}, because nothing in this tree can re-derive them"
            );
            return 0;
        };
        let book_list = match std::fs::read_dir(dir) {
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
        let mut names_sorted = book_list;
        names_sorted.sort();
        let splits = splits(&names_sorted, &entry_headers(&text));
        let mut book_tokens = 0usize;
        let mut book_ids: Vec<u32> = Vec::new();
        for book in &splits.books_train {
            let book_text = match std::fs::read_to_string(format!("{dir}/{book}")) {
                Ok(text) => text,
                Err(error) => {
                    eprintln!("corpus: cannot read {dir}/{book}: {error}");
                    return 1;
                }
            };
            book_tokens += tok_count(&vocabulary, &book_text);
            book_ids.extend(vocabulary.encode(&book_text));
        }
        let mut book_bytes = Vec::with_capacity(book_ids.len() * 4);
        for id in &book_ids {
            book_bytes.extend_from_slice(&id.to_le_bytes());
        }
        let path = format!("{out}/books.ids");
        if let Err(error) = std::fs::write(&path, &book_bytes) {
            eprintln!("corpus: cannot write {path}: {error}");
            return 1;
        }
        println!("corpus: {path} {} bytes, {} ids, sha256 {}", book_bytes.len(), book_ids.len(), digest(&book_bytes));
        let (checked, leaked) = match leaked_goals(&text, dir, &splits.books_train, &held) {
            Ok(found) => found,
            Err(error) => {
                eprintln!("corpus: {error}");
                return 1;
            }
        };
        let repeat = 31usize;
        let total = book_tokens + repeat * proof_tokens;
        println!(
            "corpus: book half - {} train and {} held books, {} book tokens, proofs x{repeat}, proof share {:.6}, {} of {} held-out goal lines appear in a training book",
            splits.books_train.len(),
            splits.books_held.len(),
            book_tokens,
            repeat as f64 * proof_tokens as f64 / total as f64,
            leaked.len(),
            checked
        );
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
        let (checked, leaked) = match leaked_goals(&text, dir, &splits.books_train, &splits.entries_held) {
            Ok(found) => found,
            Err(error) => {
                eprintln!("corpus: {error}");
                return 1;
            }
        };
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
    if let Some(table) = args.get(1) {
        // `--vocab <merges.hex>`: the vocabulary the ids are built with, from that
        // table and the names it does not already spell.
        let union = vocabulary_names(&text, &all);
        return match Vocabulary::new(table, &union) {
            Ok(vocabulary) => {
                println!(
                    "corpus: vocab {} from {table} and {} names - 256 bytes, one id a merge, and one a name whose bytes no merge has",
                    vocabulary.len(),
                    union.len()
                );
                0
            }
            Err(error) => {
                eprintln!("corpus: {error}");
                1
            }
        };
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

#[cfg(test)]
mod tests {
    use super::*;

    /// A block is the goal and the steps that closed it, and an entry without a step
    /// is not a block.
    ///
    /// The format is the one the corpus was built with: `=== name`, the goal, each
    /// step marked `> `, and `<closed>` on its own line. `state:`, `script` and
    /// `source:` are not in the block - they describe the proof and are not what it
    /// says - and an entry with no step teaches nothing, so it is not in the corpus
    /// and not in the count.
    #[test]
    fn a_block_is_the_goal_and_its_steps() {
        let library = "\
=== a
state: closed steps=2 aux_vars=0
script 1
goal: forall p. p = p
steps:
  intros
  identity
=== b
state: open steps=0 aux_vars=0
script 2
goal: forall p. p = p
steps:
";
        let blocks = proof_blocks(library);
        assert_eq!(blocks.len(), 1, "the entry with no step is not a block");
        assert_eq!(
            blocks[0],
            "=== a\ngoal: forall p. p = p\n> intros\n> identity\n<closed>\n"
        );
        assert_eq!(entries(library).len(), 2, "both entries are read");
    }

    /// The vocabulary is the merge table plus the names it does not already spell.
    ///
    /// Two tables with the same 1800 merges give different vocabularies, which is why
    /// the number is never stated without its table: `mixture.hex` gives 2726 and
    /// `ours.hex` gives 2749, and a name whose bytes a merge already has takes that
    /// merge's id instead of a new one.
    #[test]
    fn the_vocabulary_is_the_table_plus_the_names_it_does_not_spell() {
        let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../");
        let library = std::fs::read_to_string(format!("{root}crates/burhan/library.proofs"))
            .expect("the library is in the tree");
        let names = vocabulary_names(&library, &names_in(&library).all());
        // The names are the union of the entries' and the scanner's, with no name counted
        // twice - so the check is that union, computed here, and not a number typed into
        // the assertion. The typed one was 700 and one entry with a new name made it 701.
        let scanner = names_in(&library).all();
        let entries_in: Vec<String> = library
            .lines()
            .filter_map(|l| l.strip_prefix("=== ").map(|n| n.trim().to_string()))
            .collect();
        let union: std::collections::BTreeSet<String> =
            entries_in.iter().chain(scanner.iter()).cloned().collect();
        assert_eq!(
            names.len(),
            union.len(),
            "the vocabulary's names are not the union of the entries' and the scanner's"
        );
        assert!(
            names.len() >= entries_in.len(),
            "fewer names than entries: every entry names itself"
        );
        let ours = Vocabulary::new(&format!("{root}crates/rutrix/data/new/ours.hex"), &names)
            .expect("the table is in the tree");
        // The point of the test is that a table and its names decide the size together,
        // so the size is a bound and a relation, not a number: at least the merges, at
        // most the merges plus every name, and the two tables do not agree.
        assert!(
            (256 + 1800..=256 + 1800 + names.len()).contains(&ours.len()),
            "ours.hex: {} is outside 256 bytes and 1800 merges plus {} names",
            ours.len(),
            names.len()
        );
        let merges = Vocabulary::new(&format!("{root}crates/rutrix/data/new/merges.hex"), &names)
            .expect("the table is in the tree");
        assert!(
            (256 + 1979..=256 + 1979 + names.len()).contains(&merges.len()),
            "merges.hex: {} is outside 256 bytes and 1979 merges plus {} names",
            merges.len(),
            names.len()
        );
        assert_ne!(
            merges.len(),
            ours.len(),
            "merges.hex is a third table and not a substitute for ours.hex"
        );
        let mixture = Vocabulary::new(&format!("{root}crates/rutrix/data/new/mixture.hex"), &names)
            .expect("the table is in the tree");
        // `mixture.hex` is the table the run's ids were built with, so the size to
        // compare it to is the one `build.json` states - the two are the same claim, and
        // a number typed here is a third copy of it that goes stale on its own.
        let build = std::fs::read_to_string(format!("{root}crates/rutrix/data/new/build.json"))
            .expect("the run's build.json is in the tree");
        let stated: usize = build
            .lines()
            .find(|l| l.trim_start().starts_with("\"vocab\""))
            .and_then(|l| l.rsplit(':').next())
            .and_then(|n| n.trim().trim_end_matches(',').parse().ok())
            .expect("build.json states the vocabulary");
        assert_eq!(
            mixture.len(),
            stated,
            "mixture.hex is not the vocabulary the run's build.json states"
        );
    }

    /// The token count is the number of ids the tokeniser writes.
    ///
    /// A name is one id and the bytes it replaced are gone, so the count is the ids'
    /// length - one walk of the text, not two that could disagree.
    #[test]
    fn the_token_count_is_the_number_of_ids() {
        let vocabulary = Vocabulary::from_table("", &["forall".to_string(), "identity".to_string()]);
        let text = "goal: forall p. identity p";
        assert_eq!(tok_count(&vocabulary, text), vocabulary.encode(text).len());
        assert_eq!(
            tok_count(&vocabulary, text),
            text.len() - "forall".len() - "identity".len() + 2,
            "the two names are one id each and every other byte is one"
        );
    }
}

#[cfg(test)]
mod mix_tests {
    /// The seeded shuffle in `--mix` has to be a shuffle and not a rotation: a rotation walks
    /// the corpus in order, which is the thing mixing exists to avoid, and it makes the seed
    /// decide nothing. The hand-rolled loop beside the trainer was a rotation because
    /// `Rng::f32` is in [0,1) and `as usize` of it is always zero; this one draws from a
    /// u64, and this test is what says so.
    fn shuffle_of(n: usize, seed: u64) -> Vec<usize> {
        // The functions the run calls, not a copy of them: a test that re-implements the
        // shuffle compares a copy with itself and stays green when the real one changes.
        let mut next = super::xorshift(seed);
        let mut v: Vec<usize> = (0..n).collect();
        super::shuffle_with(&mut v, &mut next);
        v
    }

    #[test]
    fn the_mix_order_is_a_shuffle_and_the_seed_moves_it() {
        let a = shuffle_of(1024, 20261222);
        let rotation: Vec<usize> = (0..1024).map(|i| (i + 1) % 1024).collect();
        assert_ne!(a, rotation, "the order is a rotation by one, not a shuffle");
        let moved = (0..1024).filter(|i| a[*i] != *i).count();
        assert!(moved > 900, "only {moved} of 1024 positions moved");
        assert_ne!(a, shuffle_of(1024, 777), "two seeds gave the same order");
    }
}
