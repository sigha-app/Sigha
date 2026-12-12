//! `claims`: every function in the input surface says what it claims, or why it
//! has no claim to make.
//!
//! The owner's plan for the input surface has four layers: a bound or a cast
//! becomes a type first, then the `claim!` macro, then the rows a measurement
//! writes, and burhan last. This is the second layer's enforcement. A function
//! in the surface that says nothing is the state the plan exists to end, and the
//! only thing that stops it coming back is a gate that refuses the next one.
//!
//! The surface is code that takes bytes from outside: format readers and
//! writers, decoders, parsers, containers. It is written down once, below, as
//! the crates whose subject that is plus the root crate's own format files, and
//! each entry carries the reason it is in the list. UI code, demo code and build
//! tooling are not in it. `crates/lawha` is the window, `crates/xtask` is the
//! tool that runs this, `crates/burhan` is a proof checker, and `tests/`,
//! `examples/` and `benches/` are not bytes that ship. Including any of them
//! would drown the number the pin is about.
//!
//! The crate list is checked against the workspace and not against the disk:
//! every member of the root `Cargo.toml` has a row saying in or out with the
//! reason, a member with no row fails, and a row for a crate the workspace no
//! longer has fails too. A new crate with a reader in it therefore cannot
//! arrive without a decision, which is the hole a hand-kept list leaves.
//!
//! A function in the surface says one of two things. There is no third:
//!
//! - `claim!(...)`, the registry's macro, in the block of doc lines and
//!   attributes above the function or anywhere in its body. The registry is
//!   `crates/sigha-claims`; this module
//!   does not keep a second copy of it and does not check what a claim says,
//!   only that the function has one.
//! - `no-claim: <the reason>`, a doc line in the block above the function, for
//!   a function that has no claim to make yet. The reason has to be specific
//!   enough for a reader to check: "the byte count depends on the strip table
//!   which nothing validates yet" is a reason, "not done yet" is not, and the
//!   empty reason, the bare `no-claim:` and a list of placeholders are refused
//!   as no marker at all.
//!
//! A function with none of these fails, and the failure names it by file and
//! line: a `claim!`, a `no-claim:` reason, a row in `gates/contracts.tsv` that
//! names the function and a bound burhan proves, or a row in `gates/trust/edges.tsv`
//! that names it and says which outside thing its value depends on. The edge table is
//! read here and validated in `cargo xtask trust`: a row is a record about a function,
//! and this module counts records. A
//! function carrying a marker whose reason is a placeholder fails too, because
//! a marker that states nothing is the silent function with extra words.
//!
//! A claim says which of three kinds it is, in the row itself, and there is no
//! fourth. The owner's rule, and the reason for it: a claim with no class is the
//! one that passes quietly and is wrong a month later.
//!
//! - `proven: <theorem>` - a proof in `crates/burhan`, and the code cites it.
//!   The gate checks that a theorem of that name is in the tree, which is as far
//!   as a text scan goes: it cannot see that the proof is about this claim, and
//!   the matrix and the review are what do.
//! - `described: <file>#<row>` - a measured description. The row is the record:
//!   the equation, the residuals at every point, the point held out of the fit,
//!   the range it was fitted on, the bound, and the sentence that says it is not
//!   a proof. The gate checks that the row exists and that it says so, and it
//!   refuses a description whose row is not in the tree.
//! - `unknown: <the reason>` - named, counted, and the reason it is not known
//!   yet. Same test as a marker's reason: a placeholder is not one.
//!
//! The class is a comment line, in the block above the function or beside the
//! `claim!` itself, because the registry's `Claim` is a struct in another crate
//! and the row a person reads is the one next to the code. The counter prints
//! all three classes on every run, including the zeroes.
//!
//! The marker is the ledger on purpose. The check reads lines: it does not
//! parse the tree, does not resolve types and does not know what a claim means.
//! A whole-tree semantic scan would cost a compile of every crate on every run
//! and would still have to guess, and the guess is the thing the marker exists
//! to replace with a sentence somebody wrote.
//!
//! Recorded, not built: a `no-claim:` reason is free text today, so a pin can be
//! driven down by writing words that state nothing. The next piece of work makes
//! every reason name a class from a closed list - the way `gates/laws/limits-classes.txt`
//! does for a limit - so a reason is a thing a reader can check and not a
//! sentence that lowers a number.
//!
//! The count of functions with none of the three is pinned in `crates/xtask/src/gates.rs`
//! as `CLAIM_PIN`, measured on the commit that wrote it, and it may only go
//! down: a count above the pin is a function that arrived silent, and a count
//! below it is a pin nobody lowered, which is a ceiling rather than a ratchet.
//! Both directions fail, like `CLIPPY_PIN`.
//!
//! What the pin cannot see is a swap: delete one silent function, add another,
//! and the count is the same, so the gate stays green. A list of every function
//! by name would catch that, and it would grow with the repository, one row per
//! function, which is the debt this marker exists to avoid paying twice. The
//! count is the trade, and it catches the case that matters: a net addition,
//! which is what new code is.
//!
//! ```text
//! cargo xtask claims              the surface against CLAIM_PIN
//! cargo xtask claims --list       every function with neither, file and line
//! cargo xtask claims --self-test  the four verdicts, on a tree forged for it
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// What a workspace member contributes to the surface.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Surface {
    /// Every file under the crate's `src/` is in it: the crate's subject is
    /// bytes from outside.
    Whole,
    /// The crate holds the window and the format files both, so its files are
    /// decided one by one by the name rules below.
    ByName,
    /// Nothing in it takes bytes from outside.
    None,
}

/// Every crate the workspace has, with the decision and the reason.
///
/// The list is checked against the members of the root `Cargo.toml`, in both
/// directions: a member with no row fails, and a row for a crate the workspace
/// no longer has fails. That is what keeps a hand-kept list honest, and it is
/// the difference between a decision and a list nobody maintains: a new crate
/// with a reader in it cannot arrive without somebody saying which it is.
const CRATES: [(&str, Surface, &str); 31] = [
    (
        ".",
        Surface::ByName,
        "the application crate: its own format files, by the name rules below, are the surface, and the window, the command line and the glue beside them are not",
    ),
    ("crates/sigha-formats", Surface::Whole, "the document formats, a reader and a writer for each"),
    ("crates/sigha-codecs", Surface::Whole, "the media decoders, the containers and the OCR tables"),
    ("crates/sigha-squashfs", Surface::Whole, "the squashfs v4 read half, an AppImage's payload"),
    ("crates/sigha-net", Surface::Whole, "the bytes that come back: HTTP, TLS, DER, PEM, X.509, a URL"),
    ("crates/sigha-ocr", Surface::Whole, "the OCR runner: a model file and a page image"),
    ("crates/sigha-text", Surface::Whole, "the fonts a document names: CFF, charstring, the OpenType tables"),
    ("crates/sigha-scene", Surface::Whole, "the mesh formats: obj, stl, ply, gltf"),
    ("crates/sigha-base", Surface::Whole, "the byte-level base: LZW, endian, the digests"),
    ("crates/sigha-json", Surface::Whole, "the JSON reader and writer: it parses bytes a document names"),
    ("crates/sigha-base64", Surface::Whole, "the encoding: it decodes bytes an image or a document carries"),
    ("crates/sigha-model", Surface::None, "the document model: it holds what a reader produced and reads no byte itself"),
    ("crates/sigha-audio", Surface::None, "the sample types: a container hands them to it already read"),
    ("crates/sigha-unit", Surface::None, "lengths and their units: numbers a caller hands in, not bytes"),
    ("crates/sigha-hash", Surface::Whole, "the digests the base carried: sha256, md5 and the checksums a format states"),
    ("crates/sigha-compress", Surface::Whole, "the compression the base carried: deflate, zlib, LZW and the inflate paths"),
    ("crates/sigha-draw", Surface::Whole, "DWG and DXF, the precision formats"),
    ("crates/sigha-ipc", Surface::None, "the framing between the application and an agent: a tool call, not a file"),
    ("crates/sigha-cli", Surface::None, "the command line: it chooses which reader runs and reads no byte itself"),
    ("crates/sigha-matrix-check", Surface::None, "the support matrix's own checker"),
    ("crates/sigha-raster", Surface::None, "the drawing vocabulary turned into pixels: it takes commands, not bytes"),
    ("crates/sigha-fuzz", Surface::None, "the fuzz driver: it feeds the readers, so the bytes it carries are the readers' input"),
    ("crates/sigha-guardmax", Surface::None, "a measurement instrument over one run of the readers"),
    ("crates/sigha-appimage", Surface::None, "the AppImage launcher and packer: it builds and starts the program"),
    ("crates/lawha", Surface::None, "the window"),
    ("crates/xtask", Surface::None, "the build tool that runs this check"),
    ("crates/burhan", Surface::None, "the proof checker"),
    (
        "crates/burhan-parse",
        Surface::None,
        "the generator: it writes a reader and a proof from one description, and reads no byte itself",
    ),
    (
        "crates/sigha-claims",
        Surface::None,
        "the claim registry: the macro a claim is written with and the row a measurement writes, reading no byte itself",
    ),
    ("tests/harness", Surface::None, "the harness binaries: they drive the readers from outside, and counting the driver would count the same work twice"),
    (
        "crates/sigha-xorsat",
        Surface::None,
        "the SAT solver and its instance encoder: an instrument a proof is measured with, fed a DIMACS file this tree writes and never a document it is given - the one parser in it reads the instances `gen` produced beside it",
    ),

];

/// The root crate's format files by name: a reader or a writer at the end of the
/// name, which is the same convention `laws` uses for its `readers` list.
const ROOT_SUFFIX: [&str; 2] = ["_read.rs", "_write.rs"];
/// The root crate's format files by the family at the front of the name.
const ROOT_PREFIX: [&str; 4] = ["pdf_", "font_", "shaper", "jbig2"];
/// The root crate's format files with neither a suffix nor a family, each one a
/// reader or a writer in its own right.
const ROOT_NAMED: [&str; 11] = [
    "src/ccitt.rs",
    "src/docx_edit.rs",
    "src/meta.rs",
    "src/repair.rs",
    "src/shaping_data.rs",
    "src/sniff.rs",
    "src/svg.rs",
    "src/vt/parse.rs",
    "src/xlsx_edit.rs",
    "src/zip_dir.rs",
    "src/zlib.rs",
];
/// The root crate's format directories.
const ROOT_DIRS: [&str; 2] = ["src/fetch/", "src/webp/"];
/// The root crate's files a directory above would otherwise pull in and that are
/// not the surface: the command line of the fetch route, which is the caller of
/// the parsers beside it and not one of them.
const ROOT_EXCLUDED: [&str; 1] = ["src/fetch/cli.rs"];
/// A file that is a test, wherever it sits.
const TEST_SUFFIX: [&str; 2] = ["_tests.rs", "_test.rs"];

/// What a function in the surface says about itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Says {
    /// A `claim!` above it or in its body.
    Claim,
    /// A `no-claim:` line above it, with a reason a reader can check.
    NoClaim,
    /// A `no-claim:` line whose reason is empty or a placeholder.
    NoReason,
    /// Nothing.
    Nothing,
}

/// Which of the three kinds a claim is, written in the row itself.
///
/// The owner's rule: every claim in the system is one of these three, and there
/// is no fourth. A claim with none of them is the one that passes quietly and is
/// wrong a month later, so the gate refuses it.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Class {
    /// A theorem in `crates/burhan`, named, and the code cites it.
    Proven(String),
    /// A measured description: a row in a table, which carries the equation,
    /// the residuals, the point held out of the fit, the range it was fitted on,
    /// the bound, and the sentence that it is not a proof.
    Described(String),
    /// Named and counted, with the reason it is not known yet.
    Unknown(String),
    /// A claim with no class at all.
    Missing,
    /// A claim that says two things.
    Two(Vec<String>),
    /// A class line that states nothing: `proven:` with no name, `unknown:` with
    /// no reason.
    Empty(&'static str),
}

/// The column a function's own marker puts it in, for `cargo xtask trust`.
///
/// This is not a fourth vocabulary. It is `Says` and `Class` read together once, so
/// the gate that refuses a silent function and the counter that prints a matrix
/// cannot disagree about which function is in which column: the counter takes this
/// value and adds only what `gates/contracts.tsv` says, which this module does not
/// read for the pin.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Column {
    /// A claim classed `proven:` with a theorem of that name in the tree.
    Proven,
    /// A claim classed `described:` with a row in the tree that says it is not a proof.
    Described,
    /// A claim classed `unknown:`, with a reason a reader can check.
    Unknown,
    /// A `no-claim:` reason a reader can check.
    Marked,
    /// A `no-claim:` marker that states nothing: counted as silent, and named apart.
    NoReason,
    /// Nothing at all.
    Nothing,
    /// A claim the tree does not hold up - a theorem that is not there, a row that is
    /// not there, a class that states nothing. `trust` refuses to print a matrix over
    /// it and sends the reader to `cargo xtask claims`.
    Refused,
}

/// One function in the surface, as `cargo xtask trust` reads it.
#[derive(Clone, Debug)]
pub(crate) struct SurfaceSite {
    pub(crate) file: String,
    pub(crate) name: String,
    pub(crate) line: usize,
    pub(crate) column: Column,
    /// The return type the signature states, as the signature writes it, or `None`
    /// for a function that returns nothing. It is the only thing in the scan that can
    /// tell two functions of one name apart - `tcp.rs` has a `new` that takes a clock
    /// reading and a `new` that wraps a reader - so `gates/trust/edges.tsv` names it
    /// when a row has to say which one it is about.
    pub(crate) ret: Option<String>,
    /// The type whose `impl` block this function sits in, as the header writes it, or
    /// `None` for a free function. `trust` counts a `(file, type)` pair as one unit,
    /// because that is one place a sentence about those functions would be written.
    pub(crate) unit: Option<String>,
}

#[derive(Clone, Debug)]
struct Site {
    file: String,
    line: usize,
    name: String,
    says: Says,
    class: Class,
    ret: Option<String>,
    unit: Option<String>,
}

/// One survey of the surface: what is in it, and what each function says.
struct Report {
    members: usize,
    whole: usize,
    by_name: usize,
    out: usize,
    files: usize,
    functions: usize,
    claimed: usize,
    /// The three classes, counted apart, because "how many claims are described
    /// rather than proved" is the question the counter exists to answer.
    proven: usize,
    described: usize,
    unknown: usize,
    /// Claims that are none of the three, or more than one, or name something
    /// the tree does not have. Every one of these is a refusal.
    misclassified: Vec<(Site, String)>,
    marked: usize,
    /// The contract rows in `gates/contracts.tsv`, counted by row: a site with
    /// two rows for one bound is two rows and one contract, and the summary says
    /// how many rows the table holds.
    contract_rows: usize,
    /// The surface functions a contract row names, counted by function.
    contract_functions: usize,
    /// The surface functions an edge row names, counted by function and only when no
    /// contract row already covered the same one: the two are records about a
    /// function, and a function with both is still one function.
    edge_functions: usize,
    silent: Vec<Site>,
    /// Markers that state nothing: counted as silent, and named apart so the
    /// failure can say which mistake it is.
    no_reason: Vec<Site>,
    per_group: BTreeMap<String, (usize, usize)>,
    /// Every function in the surface with the column its own marker puts it in.
    /// Read by `cargo xtask trust` and by nothing else: this module's verdict is the
    /// pin, and the counter adds the contract rows to it.
    sites: Vec<SurfaceSite>,
}

pub fn run(args: &[String]) -> i32 {
    let mut list = false;
    let mut forge = false;
    let mut root = crate::repo_root().unwrap_or_else(|| PathBuf::from("."));
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--check" => {}
            "--list" => list = true,
            "--self-test" => forge = true,
            "--root" => {
                i += 1;
                match args.get(i) {
                    Some(v) => root = PathBuf::from(v),
                    None => {
                        eprintln!("{}", USAGE);
                        return 2;
                    }
                }
            }
            other => {
                eprintln!("claims: unknown argument `{other}`");
                eprintln!("{USAGE}");
                return 2;
            }
        }
        i += 1;
    }
    if forge {
        return self_test();
    }
    let report = match survey(&root) {
        Ok(r) => r,
        Err(Refusal::Broken(e)) => {
            eprintln!("claims: {e}");
            return 2;
        }
        Err(Refusal::Refused(lines)) => {
            for line in lines {
                eprintln!("{line}");
            }
            return 1;
        }
    };
    print_report(&report, crate::gates::CLAIM_PIN);
    if list {
        for site in &report.silent {
            println!("claims:   {}:{} {}", site.file, site.line, site.name);
        }
    }
    match verdict(&report, crate::gates::CLAIM_PIN) {
        Ok(()) => 0,
        Err(lines) => {
            for line in lines {
                eprintln!("{line}");
            }
            1
        }
    }
}

const USAGE: &str = "usage: cargo xtask claims [--check] [--list] [--root DIR] | --self-test";

/// The two decisions, apart from the printing: whether the markers that are
/// there state a reason, and whether the count is the pin. A function returns
/// the lines to print so a test can drive it without reading stdout.
fn verdict(report: &Report, pin: usize) -> Result<(), Vec<String>> {
    let mut out = Vec::new();
    for (_, why) in &report.misclassified {
        out.push(why.clone());
    }
    for site in &report.no_reason {
        out.push(format!(
            "claims: {}:{} {} carries a `no-claim:` marker that states no reason; say what would have to be known before it can claim anything, in a sentence a reader can check",
            site.file, site.line, site.name
        ));
    }
    let count = report.silent.len();
    if count > pin {
        out.push(format!(
            "claims: {count} functions in the input surface have no claim, no `no-claim:` reason, no contract row and no edge row, against a pin of {pin}; the count may only go down, so this one has to say which it is"
        ));
        for site in report.silent.iter().take(40) {
            out.push(format!("claims:   {}:{} {}", site.file, site.line, site.name));
        }
        if count > 40 {
            out.push(format!("claims:   and {} more; `cargo xtask claims --list` prints every one", count - 40));
        }
        out.push(
            "claims: write `claim!(...)` for what it holds, a doc line `/// no-claim: <the specific reason>` above it, or a row in `gates/trust/edges.tsv` if its value cannot be a function of its arguments; `cargo xtask claims --list | grep <your file>` names the one you added"
                .to_string(),
        );
    } else if count < pin {
        out.push(format!(
            "claims: {count} functions silent, against a pin of {pin}; the pin is stale, lower CLAIM_PIN in crates/xtask/src/gates.rs to {count}"
        ));
    }
    if out.is_empty() { Ok(()) } else { Err(out) }
}

/// The contract rows in `gates/contracts.tsv` and the functions they name.
///
/// A row says a guard in a named function carries a bound, and burhan proves the
/// bound fits the field the guard feeds. That is somebody having looked at the
/// function and written down what one of its guards rests on, so the function is
/// not one of the ones nobody has said anything about - and the pin counts what
/// nobody has said anything about, not what nobody has proved.
///
/// A row whose status is `exception` says a number is not a bound, and it covers
/// nothing: the function still needs a claim or a reason of its own. A `described`
/// row covers, because a measured relation is a thing somebody wrote down; leaving
/// it out would make recording knowledge lower the count, which is backwards.
fn contract_rows(root: &Path) -> (usize, BTreeSet<(String, String)>) {
    let text = match std::fs::read_to_string(root.join("gates/contracts.tsv")) {
        Ok(text) => text,
        Err(_) => return (0, BTreeSet::new()),
    };
    let mut rows = 0;
    let mut covered = BTreeSet::new();
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() < 7 {
            continue;
        }
        // `described` counts: it says there is a measured relation at this site,
        // and a measure is somebody having looked. Only `exception` is left out,
        // because it says a number is not a bound at all.
        if fields[6] == "exception" || fields[6].is_empty() {
            continue;
        }
        let (file, function) = match fields[0].rsplit_once("::") {
            Some(pair) => pair,
            None => continue,
        };
        rows += 1;
        covered.insert((file.to_string(), function.to_string()));
    }
    (rows, covered)
}

/// The functions `gates/trust/edges.tsv` names.
///
/// An edge row is another way a function stops being silent, beside the two that were
/// already here: a claim and a `no-claim:` reason, which the function carries itself,
/// and a contract row, which is somebody else's sentence about one of its guards. An
/// edge row is the same kind of record and says something this module cannot: that the
/// value this function returns cannot be a function of its arguments at all, because
/// it reads a file, the network, a clock, the operating system, the graphics device
/// or the number of threads, and the row says which and why.
///
/// The row is read here and not validated: `cargo xtask trust` is what refuses a kind
/// nobody defined, a reason that states nothing, and a row that names a function the
/// surface does not have. A second validator here would be a second answer to the
/// same question, and the two would drift.
fn edge_rows(root: &Path) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    let Ok(text) = std::fs::read_to_string(root.join("gates/trust/edges.tsv")) else {
        return out;
    };
    for line in text.lines() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let site = line.split('\t').next().unwrap_or("");
        let Some((file, function)) = site.trim().rsplit_once("::") else {
            continue;
        };
        out.insert((file.to_string(), function.to_string()));
    }
    out
}

fn print_report(report: &Report, pin: usize) {
    println!(
        "claims: {} workspace members: {} in the surface whole, {} by name, {} out of it",
        report.members, report.whole, report.by_name, report.out
    );
    for (group, (files, functions)) in &report.per_group {
        println!("claims: {group:<24} {files:>4} files {functions:>6} functions");
    }
    println!(
        "claims: {} files, {} functions in the surface: silent: {}  claim: {}  no-claim: {}  contract: {}  edge: {}",
        report.files,
        report.functions,
        report.silent.len(),
        report.claimed,
        report.marked,
        report.contract_rows,
        report.edge_functions
    );
    println!(
        "claims: the pin is {pin}, and it counts the silent ones: no claim, no `no-claim:` reason, no contract row, no edge row"
    );
    // The three classes, counted on every run including the zeroes: a claim that
    // is described rather than proved is the number the owner asked to watch.
    println!(
        "claims: claims by class: {} proven, {} described, {} unknown, {} with no class or two",
        report.proven,
        report.described,
        report.unknown,
        report.misclassified.len()
    );
}

/// Why a survey stopped: a tree that cannot be read, or a crate list that does
/// not decide every member. The two are different answers, and only the second
/// is the check refusing the tree.
enum Refusal {
    Broken(String),
    Refused(Vec<String>),
}

impl Refusal {
    fn describe(&self) -> String {
        match self {
            Refusal::Broken(e) => e.clone(),
            Refusal::Refused(lines) => lines.join("; "),
        }
    }
}

/// Every function in the surface, and what it says.
fn survey(root: &Path) -> Result<Report, Refusal> {
    let rows = crate_rows(root)?;
    let files = surface(root, &rows)?;
    let (contract_rows, covered_by_contract) = contract_rows(root);
    let covered_by_edge = edge_rows(root);
    let mut report = Report {
        contract_rows,
        members: rows.len(),
        whole: rows.iter().filter(|(_, c, _)| *c == Surface::Whole).count(),
        by_name: rows.iter().filter(|(_, c, _)| *c == Surface::ByName).count(),
        out: rows.iter().filter(|(_, c, _)| *c == Surface::None).count(),
        files: files.len(),
        functions: 0,
        claimed: 0,
        proven: 0,
        described: 0,
        unknown: 0,
        misclassified: Vec::new(),
        marked: 0,
        contract_functions: 0,
        edge_functions: 0,
        silent: Vec::new(),
        no_reason: Vec::new(),
        per_group: BTreeMap::new(),
        sites: Vec::new(),
    };
    let theorems = theorems(root);
    let mut texts: BTreeMap<String, String> = BTreeMap::new();
    for rel in &files {
        let text = std::fs::read_to_string(root.join(rel)).map_err(|e| Refusal::Broken(format!("{rel}: {e}")))?;
        texts.insert(rel.clone(), text);
    }
    // The claims the registry's macro writes at module scope, keyed by the file
    // and function their `site:` names. They are collected first because the
    // claim lives in the crate's `claims.rs` and the function it is about lives
    // in another file.
    let mut declared: BTreeMap<(String, String), Class> = BTreeMap::new();
    for text in texts.values() {
        for d in declared_claims(text) {
            declared.insert((d.target, d.function), d.class);
        }
    }
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();
    for (rel, text) in &texts {
        let group = group_of(rel);
        let mut sites = scan(rel, text);
        for site in sites.iter_mut() {
            seen.insert((site.file.clone(), site.name.clone()));
            let Some(class) = declared.get(&(site.file.clone(), site.name.clone())) else { continue };
            match site.says {
                Says::Nothing => {
                    site.says = Says::Claim;
                    site.class = class.clone();
                }
                Says::Claim => {
                    if site.class == Class::Missing {
                        site.class = class.clone();
                    }
                }
                Says::NoClaim | Says::NoReason => report.misclassified.push((
                    site.clone(),
                    format!(
                        "claims: {}:{} {} carries a `no-claim:` marker and a `claim!` in the registry; a function says one thing",
                        site.file, site.line, site.name
                    ),
                )),
            }
        }
        let entry = report.per_group.entry(group).or_insert((0, 0));
        entry.0 += 1;
        entry.1 += sites.len();
        report.functions += sites.len();
        for site in sites {
            let says = site.says;
            let column;
            match says {
                Says::Claim => {
                    report.claimed += 1;
                    let class = site.class.clone();
                    match classify(root, &site, &class, &theorems) {
                        Ok(Some(which)) => {
                            column = match which {
                                ClassWord::Proven => {
                                    report.proven += 1;
                                    Column::Proven
                                }
                                ClassWord::Described => {
                                    report.described += 1;
                                    Column::Described
                                }
                                ClassWord::Unknown => {
                                    report.unknown += 1;
                                    Column::Unknown
                                }
                            };
                        }
                        // `classify` answers one of the three or refuses; a claim it
                        // has nothing to add about is not a column this counter can
                        // read, so it is refused rather than guessed at.
                        Ok(None) => column = Column::Refused,
                        Err(why) => {
                            report.misclassified.push((site.clone(), why));
                            column = Column::Refused;
                        }
                    }
                }
                Says::NoClaim => {
                    report.marked += 1;
                    column = Column::Marked;
                }
                Says::NoReason => {
                    report.no_reason.push(Site {
                        file: site.file.clone(),
                        line: site.line,
                        name: site.name.clone(),
                        says,
                        class: site.class.clone(),
                        ret: site.ret.clone(),
                        unit: site.unit.clone(),
                    });
                    column = Column::NoReason;
                }
                Says::Nothing => column = Column::Nothing,
            }
            report.sites.push(SurfaceSite {
                file: site.file.clone(),
                name: site.name.clone(),
                line: site.line,
                column,
                ret: site.ret.clone(),
                unit: site.unit.clone(),
            });
            if matches!(says, Says::Nothing | Says::NoReason) {
                // A row's key names a site exactly: the file from the workspace root
                // and the function. It used to be `site.file.ends_with(file)`, which is
                // a suffix test and not a key, and the two counters disagreed because of
                // it: `src/pdf_text.rs` is the root crate's file and also the tail of
                // `crates/sigha-formats/src/pdf_text.rs`, so one row covered two
                // functions. Both tables are written with full paths now and both are
                // read exactly, because two matching rules in one tree is one rule too
                // many.
                let names = |set: &BTreeSet<(String, String)>| {
                    set.iter().any(|(file, function)| &site.name == function && site.file == *file)
                };
                let covered = says == Says::Nothing && names(&covered_by_contract);
                let edge = says == Says::Nothing && !covered && names(&covered_by_edge);
                if covered {
                    report.contract_functions += 1;
                } else if edge {
                    report.edge_functions += 1;
                } else {
                    report.silent.push(site);
                }
            }
        }
    }
    for (target, function) in declared.keys() {
        if !seen.contains(&(target.clone(), function.clone())) {
            report.misclassified.push((
                Site {
                    file: target.clone(),
                    line: 0,
                    name: function.clone(),
                    says: Says::Claim,
                    class: Class::Missing,
                    ret: None,
                    unit: None,
                },
                format!(
                    "claims: a `claim!` names `{target}::{function}` and that function is not in the surface; the site has to name the cast's own function"
                ),
            ));
        }
    }
    Ok(report)
}

/// The sites, for `cargo xtask trust`.
///
/// A tree this scan refuses is an error here too: a matrix over a tree whose claims
/// do not hold up is a table of numbers about nothing, and printing it would let the
/// counter go green over the one thing it cannot check.
pub(crate) fn surface_sites(root: &Path) -> Result<Vec<SurfaceSite>, String> {
    match survey(root) {
        Ok(report) => Ok(report.sites),
        Err(Refusal::Broken(why)) => Err(why),
        Err(Refusal::Refused(lines)) => Err(lines.join("; ")),
    }
}

/// The group a path belongs to, for the per-line table: the crate, or the root
/// crate for the format files it holds.
pub(crate) fn group_of(rel: &str) -> String {
    match rel.split_once('/') {
        Some(("crates", rest)) => match rest.split_once('/') {
            Some((crate_name, _)) => format!("crates/{crate_name}"),
            None => rel.to_string(),
        },
        _ => "src (root crate)".to_string(),
    }
}

/// Every file in the surface, as paths relative to `root`, sorted.
fn surface(root: &Path, rows: &[(&'static str, Surface, &'static str)]) -> Result<Vec<String>, Refusal> {
    let mut out: Vec<String> = Vec::new();
    for (member, class, _) in rows {
        if *class == Surface::None {
            continue;
        }
        let base = if *member == "." { root.to_path_buf() } else { root.join(member) };
        let src = base.join("src");
        if !src.is_dir() {
            if *class == Surface::ByName {
                continue;
            }
            return Err(Refusal::Broken(format!(
                "{member} is in the surface and has no src/ directory; the list and the tree disagree"
            )));
        }
        let mut all: Vec<String> = Vec::new();
        walk(&src, root, &mut all).map_err(Refusal::Broken)?;
        if *class == Surface::ByName {
            all.retain(|rel| root_in_scope(rel));
        }
        out.extend(all);
    }
    out.retain(|rel| !is_test_file(rel));
    out.sort();
    out.dedup();
    Ok(out)
}

/// The crate list against the workspace, in both directions.
fn crate_rows(root: &Path) -> Result<Vec<(&'static str, Surface, &'static str)>, Refusal> {
    let members = workspace_members(root).map_err(Refusal::Broken)?;
    let mut rows = Vec::new();
    let mut problems: Vec<String> = Vec::new();
    for member in &members {
        match CRATES.iter().find(|(m, _, _)| m == member) {
            Some(row) => rows.push(*row),
            None => problems.push(format!(
                "claims: {member} is a workspace member and the crate list does not decide it; add a row saying whether it is in the surface, and why"
            )),
        }
    }
    for (member, _, _) in CRATES {
        if !members.iter().any(|m| m == member) {
            problems.push(format!(
                "claims: {member} is in the crate list and is not a workspace member any more; the list and Cargo.toml disagree"
            ));
        }
    }
    if problems.is_empty() { Ok(rows) } else { Err(Refusal::Refused(problems)) }
}

/// The workspace members, read from the root `Cargo.toml` and not from a
/// listing of the disk: a directory nobody added to the workspace is not built
/// and is not the surface either.
pub(crate) fn workspace_members(root: &Path) -> Result<Vec<String>, String> {
    let path = root.join("Cargo.toml");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out: Vec<String> = Vec::new();
    let mut in_workspace = false;
    let mut in_members = false;
    let mut has_package = false;
    for line in text.lines() {
        let t = line.trim();
        if t.starts_with('[') {
            in_workspace = t == "[workspace]";
            has_package |= t == "[package]";
            if in_members {
                return Err(format!("{}: the members array is not closed", path.display()));
            }
            continue;
        }
        if in_workspace && !in_members && t.starts_with("members") {
            let Some((_, rest)) = t.split_once('=') else { continue };
            let rest = rest.trim();
            let Some(rest) = rest.strip_prefix('[') else { continue };
            in_members = !rest.contains(']');
            push_members(rest, &mut out);
            continue;
        }
        if in_members {
            in_members = !t.contains(']');
            push_members(t, &mut out);
        }
    }
    // The root package is a member of its own workspace whether or not the
    // array names it, and it is the one with the window in it.
    if has_package {
        out.push(".".to_string());
    }
    let mut expanded: Vec<String> = Vec::new();
    for member in out {
        if member.contains('*') {
            expanded.extend(expand_glob(root, &member)?);
        } else {
            expanded.push(member);
        }
    }
    expanded.sort();
    expanded.dedup();
    if expanded.is_empty() {
        return Err(format!("{}: no workspace members found", path.display()));
    }
    Ok(expanded)
}

/// The paths in one line of the members array.
fn push_members(line: &str, out: &mut Vec<String>) {
    let line = match line.split_once('#') {
        Some((before, _)) => before,
        None => line,
    };
    for item in line.split(',') {
        let item = item.trim().trim_end_matches(']').trim().trim_matches('"').trim();
        if !item.is_empty() {
            out.push(item.to_string());
        }
    }
}

/// `crates/*` and nothing more clever: a member is a path, and the one shape
/// worth expanding is a directory of crates.
fn expand_glob(root: &Path, member: &str) -> Result<Vec<String>, String> {
    let Some((dir, pattern)) = member.rsplit_once('/') else {
        return Err(format!("{member}: a member with a glob and no directory"));
    };
    let entries = std::fs::read_dir(root.join(dir)).map_err(|e| format!("{dir}: {e}"))?;
    let mut out = Vec::new();
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().to_string();
        let matches = match pattern.split_once('*') {
            Some((head, tail)) => name.starts_with(head) && name.ends_with(tail),
            None => name == pattern,
        };
        if matches && entry.path().join("Cargo.toml").is_file() {
            out.push(format!("{dir}/{name}"));
        }
    }
    if out.is_empty() {
        return Err(format!("{member}: no directory matches"));
    }
    Ok(out)
}

/// Whether one of the root crate's own files is a format file.
fn root_in_scope(rel: &str) -> bool {
    if ROOT_EXCLUDED.contains(&rel) || is_test_file(rel) {
        return false;
    }
    let name = rel.rsplit('/').next().unwrap_or(rel);
    if ROOT_SUFFIX.iter().any(|s| name.ends_with(s)) {
        return true;
    }
    if ROOT_PREFIX.iter().any(|p| name.starts_with(p)) {
        return true;
    }
    if ROOT_NAMED.contains(&rel) {
        return true;
    }
    ROOT_DIRS.iter().any(|d| rel.starts_with(d))
}

fn is_test_file(rel: &str) -> bool {
    if TEST_SUFFIX.iter().any(|s| rel.ends_with(s)) {
        return true;
    }
    rel.split('/').any(|part| part == "tests" || part == "examples" || part == "benches")
}

fn walk(dir: &Path, root: &Path, out: &mut Vec<String>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
        let path = entry.path();
        if path.is_dir() {
            walk(&path, root, out)?;
            continue;
        }
        if path.extension().and_then(|e| e.to_str()) != Some("rs") {
            continue;
        }
        let rel = path
            .strip_prefix(root)
            .map_err(|_| format!("{}: not under {}", path.display(), root.display()))?
            .to_string_lossy()
            .replace('\\', "/");
        out.push(rel);
    }
    Ok(())
}

/// A claim written at module scope, which is how the registry's macro is used:
/// it expands to a module and a test, so it cannot sit inside the function it is
/// about. The `site:` field names that function, and that is the row the claim
/// covers.
struct Declared {
    /// The file the `site:` names, as the site writes it.
    target: String,
    /// The function in that file.
    function: String,
    class: Class,
}

/// The claims one file declares at module scope.
///
/// `site:` is written `path::fn | the code on the line`, the same key
/// `gates/laws/casts.txt` uses, so the file and the function are the first two
/// fields of that string.
fn declared_claims(text: &str) -> Vec<Declared> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out: Vec<Declared> = Vec::new();
    for (i, line) in lines.iter().enumerate() {
        let t = line.trim();
        if !t.starts_with("claim!") {
            continue;
        }
        let mut site: Option<String> = None;
        for next in lines.iter().skip(i).take(40) {
            if let Some(at) = next.find("site:") {
                let rest = next[at + "site:".len()..].trim_start();
                if let Some(rest) = rest.strip_prefix('"')
                    && let Some((value, _)) = rest.split_once('"')
                {
                    site = Some(value.to_string());
                    break;
                }
            }
        }
        let Some(site) = site else { continue };
        let Some((place, _)) = site.split_once(" | ") else { continue };
        let Some((file, function)) = place.rsplit_once("::") else { continue };
        let block_start = block_above(&lines, i);
        let block = lines[block_start..=i].join("\n");
        out.push(Declared {
            target: file.to_string(),
            function: function.to_string(),
            class: class_of(&block, ""),
        });
    }
    out
}

/// What each function in one file says. Text only: no parse, no types, no
/// resolution. The one place it looks past a line is the body, because a claim
/// is usually written where the arithmetic it is about sits, and finding the
/// body's end needs the braces.
fn scan(rel: &str, text: &str) -> Vec<Site> {
    let lines: Vec<&str> = text.lines().collect();
    let end = test_module_cut(&lines);
    let starts = line_starts(text);
    let mut fns: Vec<(usize, String)> = Vec::new();
    for (i, line) in lines.iter().enumerate().take(end) {
        if let Some(name) = fn_name(line) {
            fns.push((i, name));
        }
    }
    let units = impl_types(&lines);
    let mut out: Vec<Site> = Vec::with_capacity(fns.len());
    for (i, name) in &fns {
        let block_start = block_above(&lines, *i);
        let block = lines[block_start..=*i].join("\n");
        let body_end = body_end(text, starts[*i]);
        let body = &text[starts[*i]..body_end];
        let marker = marker_reason(&block);
        let says = match marker {
            Some(reason) if reason_is_specific(&reason) => Says::NoClaim,
            Some(_) => Says::NoReason,
            None if block.contains("claim!") || body.contains("claim!") => Says::Claim,
            None => Says::Nothing,
        };
        let class = if says == Says::Claim { class_of(&block, body) } else { Class::Missing };
        let ret = return_type(&lines, *i);
        out.push(Site {
            file: rel.to_string(),
            line: i + 1,
            name: name.clone(),
            says,
            class,
            ret,
            unit: units.get(*i).cloned().flatten(),
        });
    }
    out
}

/// The type of the innermost `impl` block each line sits in, or `None` at file scope.
///
/// A unit is `(file, type)`: two `impl` blocks for one type in one file are one place a
/// sentence can be written, and the same type in two files is two places. The header is
/// read for its type and the brace depth says where the block ends, so `impl<'a> Bits<'a>`
/// and `impl Default for Bits` in one file are one unit and `Bits` in two files is two.
/// The braces are counted on the line with its comment and the contents of its string and
/// char literals removed, because a brace inside one of those is not a brace.
fn impl_types(lines: &[&str]) -> Vec<Option<String>> {
    let mut out: Vec<Option<String>> = Vec::with_capacity(lines.len());
    let mut open: Vec<(String, usize)> = Vec::new();
    let mut pending: Option<String> = None;
    let mut depth: usize = 0;
    for line in lines {
        out.push(open.last().map(|(ty, _)| ty.clone()));
        let code = strip_code(line);
        if let Some(ty) = impl_header_type(&code) {
            pending = Some(ty);
        }
        for byte in code.bytes() {
            match byte {
                b'{' => {
                    depth += 1;
                    if let Some(ty) = pending.take() {
                        open.push((ty, depth));
                    }
                }
                b'}' => {
                    depth = depth.saturating_sub(1);
                    // Read the depth before popping: `while let Some(..) = open.last()` holds
                    // the borrow through the body, and `pop` needs it mutable.
                    while open.last().is_some_and(|(_, at)| *at > depth) {
                        open.pop();
                    }
                }
                _ => {}
            }
        }
    }
    out
}

/// The line with its comment and the contents of its string and char literals removed, so
/// a brace inside one of them is not a brace and a `//` inside a string is not a comment.
fn strip_code(line: &str) -> String {
    let b = line.as_bytes();
    let mut out = String::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            b'/' if i + 1 < b.len() && b[i + 1] == b'/' => break,
            b'"' => {
                i += 1;
                while i < b.len() {
                    if b[i] == b'\\' {
                        i += 2;
                        continue;
                    }
                    if b[i] == b'"' {
                        break;
                    }
                    i += 1;
                }
                i += 1;
                out.push('"');
            }
            // A char literal closes within a few bytes; a lifetime like `'a` has no closing
            // quote on the line and is left as text.
            b'\'' if i + 2 < b.len() && (b[i + 2] == b'\'' || b[i + 1] == b'\\') => {
                i += 1;
                while i < b.len() {
                    if b[i] == b'\\' {
                        i += 2;
                        continue;
                    }
                    if b[i] == b'\'' {
                        break;
                    }
                    i += 1;
                }
                i += 1;
                out.push('\'');
            }
            byte => {
                out.push(byte as char);
                i += 1;
            }
        }
    }
    out
}

/// The type an `impl` header names, or `None` when the line does not start one.
fn impl_header_type(code: &str) -> Option<String> {
    let mut rest = code.trim_start();
    for prefix in ["pub(crate) ", "pub(super) ", "pub "] {
        if let Some(after) = rest.strip_prefix(prefix) {
            rest = after.trim_start();
            break;
        }
    }
    if let Some(after) = rest.strip_prefix("unsafe ") {
        rest = after.trim_start();
    }
    let after = rest.strip_prefix("impl")?;
    if !after.starts_with(|c: char| c == '<' || c.is_whitespace()) {
        return None;
    }
    let mut header = after.trim_start();
    if header.starts_with('<') {
        let mut depth = 0i32;
        let mut end = None;
        for (i, c) in header.char_indices() {
            match c {
                '<' => depth += 1,
                '>' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(i + 1);
                        break;
                    }
                }
                _ => {}
            }
        }
        header = header.get(..end?)?.trim_start();
    }
    let named = match split_top_level(header, " for ") {
        Some((_, after)) => after,
        None => header,
    };
    let named = named.split('{').next()?.trim();
    let base = base_type(named);
    Some(if base.is_empty() { header.trim().to_string() } else { base })
}

/// Split at the first `sep` that is not inside a `<...>`, as `impl Trait for Type` is.
fn split_top_level<'a>(s: &'a str, sep: &str) -> Option<(&'a str, &'a str)> {
    let mut depth = 0i32;
    for (i, c) in s.char_indices() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ => {}
        }
        if depth == 0 && s.get(i..).is_some_and(|tail| tail.starts_with(sep)) {
            return Some((s.get(..i)?, s.get(i + sep.len()..)?));
        }
    }
    None
}

/// `Foo<'a, T>` -> `Foo`, `&'a mut Foo` -> `Foo`, `[u8; 4]` -> `[u8; 4]`.
fn base_type(named: &str) -> String {
    let mut flat = String::new();
    let mut depth = 0i32;
    for c in named.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ if depth == 0 => flat.push(c),
            _ => {}
        }
    }
    let mut out = flat.trim();
    if let Some(rest) = out.strip_prefix('&') {
        out = rest.trim_start();
    }
    if let Some(rest) = out.strip_prefix('\'') {
        out = match rest.split_once(char::is_whitespace) {
            Some((_, after)) => after.trim_start(),
            None => "",
        };
    }
    for prefix in ["mut ", "dyn "] {
        if let Some(rest) = out.strip_prefix(prefix) {
            out = rest.trim_start();
        }
    }
    out.trim().to_string()
}

/// The byte offset of the first character of each line.
fn line_starts(text: &str) -> Vec<usize> {
    let mut out = vec![0];
    for (i, b) in text.bytes().enumerate() {
        if b == b'\n' {
            out.push(i + 1);
        }
    }
    out
}

/// The byte offset just past the `}` that closes the block a function opens, or
/// the end of the file when the braces never close. Strings, char literals and
/// both kinds of comment are skipped, because a brace inside one of them is not
/// a brace: `"}"` in a parser's table would otherwise end the function at the
/// first row.
fn body_end(text: &str, start: usize) -> usize {
    let b = text.as_bytes();
    let mut i = start;
    let mut depth: i32 = 0;
    let mut opened = false;
    while i < b.len() {
        match b[i] {
            b'/' if i + 1 < b.len() && b[i + 1] == b'/' => {
                while i < b.len() && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if i + 1 < b.len() && b[i + 1] == b'*' => {
                i += 2;
                while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(b.len());
            }
            b'"' => {
                i += 1;
                while i < b.len() {
                    if b[i] == b'\\' {
                        i += 2;
                        continue;
                    }
                    if b[i] == b'"' {
                        i += 1;
                        break;
                    }
                    i += 1;
                }
            }
            // A char literal closes within three bytes; anything else is a
            // lifetime, and `&'a [u8]` in a signature must not swallow the rest
            // of the file looking for a quote.
            b'\'' if i + 2 < b.len() && b[i + 1] == b'\\' => {
                i += 2;
                while i < b.len() && b[i] != b'\'' {
                    i += 1;
                }
                i += 1;
            }
            b'\'' if i + 2 < b.len() && b[i + 2] == b'\'' => i += 3,
            b'{' => {
                depth += 1;
                opened = true;
                i += 1;
            }
            b'}' => {
                depth -= 1;
                i += 1;
                if opened && depth <= 0 {
                    return i;
                }
            }
            _ => i += 1,
        }
    }
    b.len()
}

/// The three words a class line can start with.
const CLASS_WORDS: [&str; 3] = ["proven", "described", "unknown"];

/// Which of the three a claim is, as the counter adds it up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ClassWord {
    Proven,
    Described,
    Unknown,
}

/// The class a line states, if it states one: the word at the front of a
/// comment, then a colon.
fn class_on(line: &str) -> Option<(&'static str, String)> {
    let t = line.trim();
    let t = t
        .strip_prefix("///")
        .or_else(|| t.strip_prefix("//!"))
        .or_else(|| t.strip_prefix("//"))
        .or_else(|| t.strip_prefix('*'))?;
    let t = t.trim();
    for word in CLASS_WORDS {
        if let Some(rest) = t.strip_prefix(word)
            && let Some(value) = rest.trim_start().strip_prefix(':')
        {
            return Some((word, value.trim().to_string()));
        }
    }
    None
}

/// What a claim says about its own class: the block above the function and its
/// body, both of which are where a person writes it.
fn class_of(block: &str, body: &str) -> Class {
    let mut found: Vec<(&'static str, String)> = Vec::new();
    for line in block.lines().chain(body.lines()) {
        if let Some((word, value)) = class_on(line) {
            found.push((word, value));
        }
    }
    match found.len() {
        0 => Class::Missing,
        1 => {
            let (word, value) = found.remove(0);
            if value.is_empty() {
                return Class::Empty(word);
            }
            match word {
                "proven" => Class::Proven(value),
                "described" => Class::Described(value),
                _ => Class::Unknown(value),
            }
        }
        _ => Class::Two(found.into_iter().map(|(w, _)| w.to_string()).collect()),
    }
}

/// Whether a claim's class holds up against the tree. `Ok(None)` is a claim this
/// function has nothing to add about, and `Err` is the sentence the gate prints.
fn classify(root: &Path, site: &Site, class: &Class, theorems: &BTreeSet<String>) -> Result<Option<ClassWord>, String> {
    let at = format!("{}:{} {}", site.file, site.line, site.name);
    match class {
        Class::Missing => Err(format!(
            "claims: {at} carries a claim and no class; every claim is one of `proven: <the theorem>`, `described: <file>#<row>`, or `unknown: <the reason it is not known yet>`"
        )),
        Class::Two(words) => Err(format!(
            "claims: {at} carries {} classes ({}); a claim is one of the three, and a row that says two things is the fourth",
            words.len(),
            words.join(", ")
        )),
        Class::Empty(word) => Err(format!(
            "claims: {at} says `{word}:` and nothing after it; the line has to name the theorem, the row, or the reason"
        )),
        Class::Proven(name) => {
            if theorems.contains(name) {
                Ok(Some(ClassWord::Proven))
            } else {
                Err(format!(
                    "claims: {at} says `proven: {name}` and no theorem of that name is in the tree; a proof is a `fn` under `crates/burhan` or a name in a `gates/matrix/*.tsv` row"
                ))
            }
        }
        Class::Described(spec) => match described_row(root, spec) {
            Ok(()) => Ok(Some(ClassWord::Described)),
            Err(why) => Err(format!("claims: {at} says `described: {spec}` and {why}")),
        },
        Class::Unknown(reason) => {
            if reason_is_specific(reason) {
                Ok(Some(ClassWord::Unknown))
            } else {
                Err(format!(
                    "claims: {at} says `unknown:` with no reason a reader can check; say what would have to be known first"
                ))
            }
        }
    }
}

/// Every theorem name the tree has: the first column of each `gates/matrix/*.tsv`
/// data row, and every `fn` under `crates/burhan`. The gate can see that the name
/// exists, not that the proof is about this claim; that is what the review and
/// the matrix are for, and this says so rather than pretending otherwise.
fn theorems(root: &Path) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = BTreeSet::new();
    let matrix = root.join("gates/matrix");
    if let Ok(entries) = std::fs::read_dir(&matrix) {
        for entry in entries.flatten() {
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) != Some("tsv") {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&path) else { continue };
            for line in text.lines() {
                if line.trim().is_empty() || line.trim_start().starts_with('#') {
                    continue;
                }
                if let Some(name) = line.split('\t').next() {
                    let name = name.trim();
                    if !name.is_empty() {
                        out.insert(name.to_string());
                    }
                }
            }
        }
    }
    let burhan = root.join("crates/burhan");
    if let Ok(texts) = collect_rs(&burhan) {
        for text in texts {
            for line in text.lines() {
                let t = line.trim();
                if let Some(rest) = t.strip_prefix("fn ")
                    .or_else(|| t.strip_prefix("pub fn "))
                    .or_else(|| t.strip_prefix("pub(crate) fn "))
                {
                    let name: String = rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
                    if !name.is_empty() {
                        out.insert(name);
                    }
                }
            }
        }
    }
    out
}

fn collect_rs(dir: &Path) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            out.extend(collect_rs(&path)?);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs")
            && let Ok(text) = std::fs::read_to_string(&path)
        {
            out.push(text);
        }
    }
    Ok(out)
}

/// Whether the row a `described:` names is in the tree, and whether that row
/// says what it is: a measurement, not a proof.
fn described_row(root: &Path, spec: &str) -> Result<(), String> {
    let Some((path, id)) = spec.rsplit_once('#') else {
        return Err("a description names a row, `path#row`, and this names no row".to_string());
    };
    let file = root.join(path.trim());
    let text = std::fs::read_to_string(&file)
        .map_err(|_| format!("{path} is not in the tree; a description is a row that exists"))?;
    let id = id.trim();
    for line in text.lines() {
        if line.trim_start().starts_with('#') || line.trim().is_empty() {
            continue;
        }
        if line.split('\t').next().map(str::trim) != Some(id) {
            continue;
        }
        let lower = line.to_ascii_lowercase();
        if lower.contains("not a proof") || lower.contains("not-a-proof") {
            return Ok(());
        }
        return Err(format!(
            "{path} has the row and the row does not say it is not a proof; a description is measured, and the row has to say so"
        ));
    }
    Err(format!("{path} has no row `{id}`"))
}

/// The reason on the first `no-claim:` line in a block, if there is one.
fn marker_reason(block: &str) -> Option<String> {
    for line in block.lines() {
        if let Some(at) = line.find("no-claim:") {
            return Some(line[at + "no-claim:".len()..].trim().to_string());
        }
    }
    None
}

/// Whether a reason says something a reader can check. A reason has to be a
/// sentence about the code, so the empty one, a handful of words and the
/// placeholders that mean "nobody looked" are all refused. The list is short on
/// purpose: a longer one would be a style guide, and this is a gate.
pub(crate) fn reason_is_specific(reason: &str) -> bool {
    let reason = reason.trim().trim_end_matches(['.', ';', ',']).trim();
    if reason.is_empty() {
        return false;
    }
    if reason.split_whitespace().count() < 3 {
        return false;
    }
    let lower = reason.to_ascii_lowercase();
    const PLACEHOLDERS: [&str; 8] = [
        "todo",
        "tbd",
        "not done yet",
        "not yet",
        "later",
        "n/a",
        "unfinished",
        "not examined",
    ];
    !PLACEHOLDERS.contains(&lower.as_str())
}

/// Where the file's test module starts, or the line count when it has none.
/// A `#[cfg(test)]` on a `mod` is the test module and everything under it is
/// test code; on a single function it is not, and the function stays in the
/// count like any other, because the counter cannot tell it apart without a
/// parse and a wrong exclusion is a hole in the surface.
fn test_module_cut(lines: &[&str]) -> usize {
    for (i, line) in lines.iter().enumerate() {
        let t = line.trim();
        if !t.starts_with("#[cfg(test)]") {
            continue;
        }
        let rest = t.trim_start_matches("#[cfg(test)]").trim();
        if rest.starts_with("mod ") || rest.starts_with("pub mod ") {
            return i;
        }
        if !rest.is_empty() {
            continue;
        }
        for next in lines.iter().skip(i + 1) {
            let t = next.trim();
            if t.is_empty() || t.starts_with("//") || t.starts_with("#[") {
                continue;
            }
            if t.starts_with("mod ") || t.starts_with("pub mod ") {
                return i;
            }
            break;
        }
    }
    lines.len()
}

/// The name on a `fn` definition line. A declaration in a trait has no body and
/// is not a function this check can ask anything of, so it is not one.
fn fn_name(line: &str) -> Option<String> {
    let t = line.trim();
    if t.starts_with("//") || t.starts_with('*') || t.starts_with("/*") {
        return None;
    }
    let mut rest = t;
    loop {
        let stripped = [
            "pub(crate) ",
            "pub(super) ",
            "pub ",
            "const ",
            "async ",
            "unsafe ",
            "default ",
            "extern \"C\" ",
            "extern \"Rust\" ",
        ]
        .iter()
        .find_map(|q| rest.strip_prefix(q));
        match stripped {
            Some(r) => rest = r,
            None => break,
        }
    }
    let rest = rest.strip_prefix("fn ")?;
    let name: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if name.is_empty() {
        return None;
    }
    if t.trim_end().ends_with(';') {
        return None;
    }
    Some(name)
}

/// The return type a signature states, or `None` when it states none.
///
/// The signature is read as lines and not as bytes: it can run over several lines, and
/// a byte slice of a fixed length would cut a character in half. The text after `->`
/// up to the `{` that opens the body, with the whitespace collapsed, is the type; a
/// `where` clause is cut off, because the type is what a reader writes in the edge
/// table and `T where T: Copy` is not a type. This is a text scan and it says so: a
/// `{` inside a const generic would end it early, and a discriminator that then
/// matches nothing is refused rather than guessed at.
fn return_type(lines: &[&str], i: usize) -> Option<String> {
    let mut head = String::new();
    let mut opened = false;
    for line in lines.iter().skip(i).take(12) {
        if let Some(at) = line.find('{') {
            head.push_str(&line[..at]);
            opened = true;
            break;
        }
        if line.trim_end().ends_with(';') {
            return None;
        }
        head.push_str(line);
        head.push(' ');
    }
    if !opened {
        return None;
    }
    let at = head.rfind("->")?;
    let mut ty: String = head[at + 2..].split_whitespace().collect::<Vec<_>>().join(" ");
    if let Some(where_at) = ty.find(" where ") {
        ty.truncate(where_at);
    }
    if ty.is_empty() { None } else { Some(ty) }
}

/// The first line of the block of doc lines and attributes above a function.
fn block_above(lines: &[&str], i: usize) -> usize {
    let mut j = i;
    while j > 0 {
        let t = lines[j - 1].trim();
        let attached = t.starts_with("///")
            || t.starts_with("//")
            || t.starts_with("claim!")
            || t.starts_with("#[")
            || t.starts_with("/*")
            || t.starts_with('*')
            || t.ends_with("*/");
        if !attached {
            break;
        }
        j -= 1;
    }
    j
}

/// The four verdicts on a tree forged for them, because a gate that has never
/// refused anything is a sentence. The forged tree holds one function of each
/// kind, and the ones that must not be counted at all: a window function, a test
/// in a `#[cfg(test)]` module, and a file under `tests/`.
fn self_test() -> i32 {
    let root = std::env::temp_dir().join(format!("xtask-claims-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let mut wrote: Vec<(String, &str)> = vec![
        (
            "crates/sigha-formats/src/reader.rs".to_string(),
            "/// Reads a length.\npub fn length(b: &[u8]) -> usize {\n    b.len()\n}\n\n\
             /// no-claim: the byte count depends on the strip table which nothing validates yet\n\
             pub fn strip_bytes(b: &[u8]) -> usize {\n    b.len()\n}\n\n\
             /// no-claim: todo\npub fn vague(b: &[u8]) -> usize {\n    b.len()\n}\n\n\
             /// no-claim:\npub fn empty(b: &[u8]) -> usize {\n    b.len()\n}\n\n\
             /// proven: add_comm_at\nclaim!(len <= MAX);\n\
             pub fn held(b: &[u8]) -> usize {\n    b.len()\n}\n\n\
             pub fn held_in_body(b: &[u8]) -> usize {\n    // described: gates/growth/rows.tsv#row-1\n    claim!(b.len() <= MAX);\n    b.len()\n}\n\n\
             /// unknown: the strip table has no validator and no fixture yet\n\
             pub fn unknown_one(b: &[u8]) -> usize {\n    claim!(b.len() <= MAX);\n    b.len()\n}\n\n\
             pub fn naked(b: &[u8]) -> usize {\n    claim!(b.len() <= MAX);\n    b.len()\n}\n\n\
             /// proven: add_comm_at\n/// unknown: the other half is not known yet\n\
             pub fn two_classes(b: &[u8]) -> usize {\n    claim!(b.len() <= MAX);\n    b.len()\n}\n\n\
             /// proven: no_such_theorem\npub fn false_proven(b: &[u8]) -> usize {\n    claim!(b.len() <= MAX);\n    b.len()\n}\n\n\
             /// unknown: todo\npub fn bad_unknown(b: &[u8]) -> usize {\n    claim!(b.len() <= MAX);\n    b.len()\n}\n\n\
             /// described: gates/growth/rows.tsv#row-9\n\
             pub fn bad_described(b: &[u8]) -> usize {\n    claim!(b.len() <= MAX);\n    b.len()\n}\n\n\
             pub fn skips(b: &[u8]) -> usize {\n    b.len()\n}\n\n\
             #[cfg(test)]\nmod tests {\n    fn a_test() {\n        assert!(true);\n    }\n}\n",
        ),
        (
            "crates/sigha-formats/src/claims.rs".to_string(),
            "// A claim written at module scope, the way the registry's macro is used.\n\
             // proven: add_comm_at\n\
             claim!(about_skips, site: \"crates/sigha-formats/src/reader.rs::skips | b.len()\", claim: \"c\", limit: \"l\", ceiling: 1u128, fits: u8);\n\n\
             // unknown: nothing bounds this one yet\n\
             claim!(about_nothing, site: \"crates/sigha-formats/src/reader.rs::not_a_function | x\", claim: \"c\", limit: \"l\", ceiling: 1u128, fits: u8);\n",
        ),
        (
            "gates/matrix/theorems.tsv".to_string(),
            "# The theorem names this forged tree has.\nadd_comm_at\tinstance\tpeano.rs\n",
        ),
        (
            "gates/growth/rows.tsv".to_string(),
            "# The measured rows this forged tree has, one per line.\nrow-1\tgrid 17x1, residual 0 at every point, held out (9,0)\tmeasured, not a proof\n",
        ),
        (
            "crates/lawha/src/window.rs".to_string(),
            "pub fn paint(&self) {}\npub fn resize(&mut self) {}\n",
        ),
        (
            "crates/sigha-formats/tests/suite.rs".to_string(),
            "fn a_test_that_is_not_the_surface() {}\n",
        ),
        (
            "src/pdf_read.rs".to_string(),
            "pub fn read_page(b: &[u8]) -> usize {\n    b.len()\n}\n",
        ),
        (
            "src/cli.rs".to_string(),
            "pub fn parse_args() -> usize {\n    0\n}\n",
        ),
    ];
    for (member, _, _) in CRATES {
        if member == "." {
            continue;
        }
        let dir = root.join(member).join("src");
        if let Err(e) = std::fs::create_dir_all(&dir) {
            eprintln!("claims --self-test: could not make {}: {e}", dir.display());
            return 1;
        }
    }
    if let Err(e) = std::fs::write(root.join("Cargo.toml"), manifest(Some("crates/newcodec"), None)) {
        eprintln!("claims --self-test: could not write the manifest: {e}");
        return 1;
    }
    let undecided = match survey(&root) {
        Err(Refusal::Refused(lines)) => lines.join(" "),
        _ => String::new(),
    };
    if let Err(e) = std::fs::write(root.join("Cargo.toml"), manifest(None, Some("tests/harness"))) {
        eprintln!("claims --self-test: could not write the manifest: {e}");
        return 1;
    }
    let stale = match survey(&root) {
        Err(Refusal::Refused(lines)) => lines.join(" "),
        _ => String::new(),
    };
    if let Err(e) = std::fs::write(root.join("Cargo.toml"), manifest(None, None)) {
        eprintln!("claims --self-test: could not write the manifest: {e}");
        return 1;
    }
    for (rel, text) in wrote.drain(..) {
        let path = root.join(&rel);
        if let Some(parent) = path.parent()
            && let Err(e) = std::fs::create_dir_all(parent)
        {
            eprintln!("claims --self-test: could not make {}: {e}", parent.display());
            return 1;
        }
        if let Err(e) = std::fs::write(&path, text) {
            eprintln!("claims --self-test: could not write {}: {e}", path.display());
            return 1;
        }
    }
    let report = match survey(&root) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("claims --self-test: {}", e.describe());
            return 1;
        }
    };
    let mut failures: Vec<String> = Vec::new();
    let mut checks = 0usize;
    let mut check = |what: &str, got: bool| {
        checks += 1;
        if !got {
            failures.push(what.to_string());
        }
    };
    check(
        "the forged tree has exactly fourteen functions in the surface",
        report.functions == 14,
    );
    check("nine functions carry a claim", report.claimed == 9);
    check("two claims are proven, one of them declared at module scope", report.proven == 2);
    check("one claim is described", report.described == 1);
    check("one claim is unknown", report.unknown == 1);
    check("six claims are misclassified", report.misclassified.len() == 6);
    check("one function carries a reason", report.marked == 1);
    check("four functions are silent", report.silent.len() == 4);
    check("two markers state no reason", report.no_reason.len() == 2);
    let silent_names: Vec<&str> = report.silent.iter().map(|s| s.name.as_str()).collect();
    check(
        "the silent ones are the two unmarked functions and the two vague markers",
        silent_names == vec!["length", "vague", "empty", "read_page"],
    );
    // A contract row says a guard in a function carries a proved bound, so that
    // function is not one nobody has said anything about. An exception row says a
    // number is not a bound, and it covers nothing.
    let table = "crates/sigha-formats/src/reader.rs::length\t8\t255\tw <= 255\tbounds::cast_fits\tif n > 255 {\tproved\t\n\
                 src/pdf_read.rs::read_page\t8\t255\tw <= 255\tmeasured\tif n > 255 {\tdescribed\tthe relation is measured and not proved\n\
                 crates/sigha-formats/src/reader.rs::vague\t8\t255\t\t\tif n > 255 {\texception\tnot a bound\n";
    if let Err(e) = std::fs::write(root.join("gates/contracts.tsv"), table) {
        eprintln!("claims --self-test: could not write the contracts table: {e}");
        return 1;
    }
    let covered = match survey(&root) {
        Ok(report) => report,
        Err(_) => {
            eprintln!("claims --self-test: the forged tree with a contracts table did not survey");
            return 1;
        }
    };
    check("a contract row takes a function out of the silent set", covered.silent.len() == 2);
    check(
        "a proved row and a described row are both counted, and the exception is not",
        covered.contract_rows == 2
    );
    check("each counted row covers the function it names", covered.contract_functions == 2);
    let covered_names: Vec<&str> = covered.silent.iter().map(|s| s.name.as_str()).collect();
    check(
        "the functions a proved row and a described row name are not silent, and the exception's still is",
        covered_names == vec!["vague", "empty"],
    );
    // The table is the tree's, so it goes again: the checks after this one survey
    // the same forged tree and would otherwise be reading a tree this check made.
    let _ = std::fs::remove_file(root.join("gates/contracts.tsv"));
    check(
        "the window, the test module, the tests/ file and the CLI are not counted",
        !report
            .silent
            .iter()
            .chain(report.no_reason.iter())
            .any(|s| s.name.contains("paint") || s.name.contains("a_test") || s.name.contains("parse_args")),
    );
    check(
        "a workspace member the crate list does not decide is refused, by name",
        undecided.contains("crates/newcodec"),
    );
    check(
        "a row the workspace no longer backs is refused, by name",
        stale.contains("tests/harness"),
    );
    let why: String = match verdict(&report, report.silent.len()) {
        Err(lines) => lines.join("\n"),
        Ok(()) => String::new(),
    };
    check("a claim with no class is refused", why.contains("naked carries a claim and no class"));
    check("a claim with two classes is refused", why.contains("two_classes carries 2 classes"));
    check(
        "a `proven:` name the tree does not have is refused",
        why.contains("false_proven says `proven: no_such_theorem`"),
    );
    check("an `unknown:` with a placeholder is refused", why.contains("bad_unknown says `unknown:` with no reason"));
    check(
        "a module-scope claim naming a function that is not in the surface is refused",
        why.contains("not_a_function` and that function is not in the surface"),
    );
    check(
        "a `described:` row that is not there is refused",
        why.contains("bad_described says `described: gates/growth/rows.tsv#row-9`"),
    );
    check("a count above the pin refuses", verdict(&report, report.silent.len() - 1).is_err());
    check("a count below the pin refuses", verdict(&report, report.silent.len() + 1).is_err());
    let clean = "/// Reads a length.\npub fn length(b: &[u8]) -> usize {\n    b.len()\n}\n\n\
                 /// no-claim: the strip table has no validator and no fixture\n\
                 pub fn strip_bytes(b: &[u8]) -> usize {\n    b.len()\n}\n\n\
                 /// proven: add_comm_at\nclaim!(len <= MAX);\n\
                 pub fn held(b: &[u8]) -> usize {\n    b.len()\n}\n\n\
                 pub fn held_in_body(b: &[u8]) -> usize {\n    // described: gates/growth/rows.tsv#row-1\n    claim!(b.len() <= MAX);\n    b.len()\n}\n\n\
                 /// unknown: the strip table has no validator and no fixture yet\n\
                 pub fn unknown_one(b: &[u8]) -> usize {\n    claim!(b.len() <= MAX);\n    b.len()\n}\n\n\
                 pub fn skips(b: &[u8]) -> usize {\n    b.len()\n}\n";
    if let Err(e) = std::fs::write(root.join("crates/sigha-formats/src/reader.rs"), clean) {
        eprintln!("claims --self-test: could not rewrite the reader: {e}");
        return 1;
    }
    let clean_claims = "// proven: add_comm_at\n\
                        claim!(about_skips, site: \"crates/sigha-formats/src/reader.rs::skips | b.len()\", claim: \"c\", limit: \"l\", ceiling: 1u128, fits: u8);\n";
    if let Err(e) = std::fs::write(root.join("crates/sigha-formats/src/claims.rs"), clean_claims) {
        eprintln!("claims --self-test: could not rewrite the claims module: {e}");
        return 1;
    }
    let report = match survey(&root) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("claims --self-test: {}", e.describe());
            return 1;
        }
    };
    check(
        "a tree where every claim says one class has nothing misclassified",
        report.misclassified.is_empty(),
    );
    check(
        "and its three classes are one each, with two silent functions left",
        report.proven == 2 && report.described == 1 && report.unknown == 1 && report.silent.len() == 2,
    );
    check(
        "the tree with every claim classified passes at its own count",
        verdict(&report, report.silent.len()).is_ok(),
    );
    let _ = std::fs::remove_dir_all(&root);
    if failures.is_empty() {
        println!(
            "claims --self-test: {checks} checks, 0 failed; the four verdicts, both pin directions, both directions of the crate list, the three classes and the contract rows refuse what they should"
        );
        0
    } else {
        for f in &failures {
            eprintln!("claims --self-test: FAILED: {f}");
        }
        eprintln!("claims --self-test: {} checks failed", failures.len());
        1
    }
}

/// The root manifest of the forged tree: the members the list knows, plus one
/// the list does not decide when `extra` names it, and minus one the list does
/// decide when `skip` names it. The two directions of the crate check, and the
/// tree the four verdicts are read on.
fn manifest(extra: Option<&str>, skip: Option<&str>) -> String {
    let mut out = String::from("[workspace]\nmembers = [\n");
    for (member, _, _) in CRATES {
        if member == "." || Some(member) == skip {
            continue;
        }
        out.push_str(&format!("    \"{member}\",\n"));
    }
    if let Some(extra) = extra {
        out.push_str(&format!("    \"{extra}\",\n"));
    }
    out.push_str("]\n\n[package]\nname = \"sigha\"\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_marker_needs_a_reason_a_reader_can_check() {
        assert!(!reason_is_specific(""));
        assert!(!reason_is_specific("todo"));
        assert!(!reason_is_specific("not done yet"));
        assert!(!reason_is_specific("later."));
        assert!(!reason_is_specific("two words"));
        assert!(reason_is_specific("the strip table has no validator yet"));
    }

    #[test]
    fn a_class_line_is_one_of_three_words_at_the_front_of_a_comment() {
        assert_eq!(class_on("/// proven: add_comm_at"), Some(("proven", "add_comm_at".to_string())));
        assert_eq!(
            class_on("    // unknown: the strip table has no validator yet"),
            Some(("unknown", "the strip table has no validator yet".to_string()))
        );
        assert_eq!(class_on("/// proves nothing"), None);
        assert_eq!(class_on("let x = \"proven: nope\";"), None);
    }

    #[test]
    fn a_claim_with_no_class_or_with_two_is_not_classified() {
        let one = scan("crates/sigha-formats/src/x.rs", "pub fn a() {}\nclaim!(x <= MAX);\n");
        assert_eq!(one[0].class, Class::Missing);
        let two = scan(
            "crates/sigha-formats/src/x.rs",
            "/// proven: t\n/// unknown: why\nclaim!(x <= MAX);\npub fn b() {}\n",
        );
        assert_eq!(two[0].class, Class::Two(vec!["proven".to_string(), "unknown".to_string()]));
        let three = scan(
            "crates/sigha-formats/src/x.rs",
            "/// described: gates/growth/rows.tsv#row-1\nclaim!(x <= MAX);\npub fn c() {}\n",
        );
        assert_eq!(three[0].class, Class::Described("gates/growth/rows.tsv#row-1".to_string()));
    }

    #[test]
    fn a_trait_declaration_is_not_a_function() {
        assert_eq!(fn_name("    fn len(&self) -> usize;"), None);
        assert_eq!(fn_name("pub fn len(&self) -> usize {"), Some("len".to_string()));
        assert_eq!(fn_name("    /// fn in a doc line"), None);
        assert_eq!(fn_name("pub(crate) const fn rows() -> usize {"), Some("rows".to_string()));
    }

    #[test]
    fn a_claim_above_a_function_binds_to_it_and_not_to_the_one_before() {
        let text = "pub fn a() {}\n\nclaim!(x <= MAX);\npub fn b() {}\n";
        let sites = scan("crates/sigha-formats/src/x.rs", text);
        assert_eq!(sites.len(), 2);
        assert_eq!(sites[0].says, Says::Nothing);
        assert_eq!(sites[1].says, Says::Claim);
    }

    #[test]
    fn the_test_module_is_not_the_surface() {
        let text = "pub fn a() {}\n\n#[cfg(test)]\nmod tests {\n    fn t() {}\n}\n";
        assert_eq!(scan("crates/sigha-formats/src/x.rs", text).len(), 1);
    }

    #[test]
    fn the_root_crate_counts_its_format_files_and_not_its_window() {
        assert!(root_in_scope("src/pdf_read.rs"));
        assert!(root_in_scope("src/font_subset.rs"));
        assert!(root_in_scope("src/fetch/m3u8.rs"));
        assert!(root_in_scope("src/vt/parse.rs"));
        assert!(!root_in_scope("src/fetch/cli.rs"));
        assert!(!root_in_scope("src/cli.rs"));
        assert!(!root_in_scope("src/vk/pipeline.rs"));
        assert!(!root_in_scope("src/pdf_table_tests.rs"));
    }
}
