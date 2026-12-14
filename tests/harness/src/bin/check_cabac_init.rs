//! Check the tree's CABAC initialisation tables against the standard.
//!
//! `tests/fixtures/cabac-init/standard.tsv` is the values of variables m and n
//! for Tables 9-12 to 9-33 of Rec. ITU-T H.264 (V16) (06/2026), transcribed
//! from the published PDF; the README beside it records where it came from and
//! how it was read. This reads that transcript and compares it with
//! `cabac_init::INIT_ALL` and `cabac_init::INIT_I` in both directions: every
//! value the standard gives has to be the value the tree holds, and every slot
//! the standard leaves out has to hold the tree's "unused" value, the zero
//! ffmpeg also keeps there.
//!
//! Three entries are a divergence the tree has agreed to and do not fail the
//! run: the I-slice contexts 399 to 401, whose values the standard gives in
//! Table 9-16 and which this tree leaves empty because nothing reads them. The
//! reason is written at the entry in `cabac_init.rs`. They are printed on every
//! run, so that they stay visible instead of becoming an exception nobody
//! remembers.
//!
//! `cargo run -p harness --features checks --bin check_cabac_init`

use std::collections::HashSet;
use std::path::Path;

use sigha_codecs::media::video::h264::cabac_init::{INIT_ALL, INIT_I};

/// The four columns of the tables: the name this check reads in the transcript,
/// the index that column has in `INIT_ALL`, and the name a report calls it.
const COLUMNS: [(&str, usize, &str); 4] = [
    ("I", 0, "I"),
    ("PB0", 1, "P/B idc0"),
    ("PB1", 2, "P/B idc1"),
    ("PB2", 3, "P/B idc2"),
];

/// The I-slice entries this tree leaves empty on purpose, with the value the
/// standard gives for them. A difference outside this list is one nobody has
/// agreed to, and the run fails on it.
const DOCUMENTED: [(usize, (i8, i16)); 3] = [(399, (31, 21)), (400, (31, 31)), (401, (25, 50))];

fn documented(ctx: usize, standard: (i8, i16)) -> bool {
    DOCUMENTED.iter().any(|&(c, v)| c == ctx && v == standard)
}

fn column(name: &str) -> Option<usize> {
    for (n, index, _) in COLUMNS {
        if n == name {
            return Some(index);
        }
    }
    None
}

fn ranges(v: &[usize]) -> String {
    let mut out: Vec<(usize, usize)> = Vec::new();
    for &x in v {
        match out.last_mut() {
            Some(last) if last.1 + 1 == x => last.1 = x,
            _ => out.push((x, x)),
        }
    }
    out.iter()
        .map(|(a, b)| if a == b { format!("{a}") } else { format!("{a}-{b}") })
        .collect::<Vec<_>>()
        .join(", ")
}

fn main() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/cabac-init/standard.tsv");
    let text = match std::fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) => {
            eprintln!("{}: {e}", path.display());
            std::process::exit(2);
        }
    };

    // (ctxIdx, column index) -> (m, n), as the standard gives them.
    let mut standard: Vec<((usize, usize), (i8, i16))> = Vec::new();
    for (n, line) in text.lines().enumerate() {
        if line.is_empty() || line.starts_with('#') || line.starts_with("ctxIdx") {
            continue;
        }
        let mut fields = line.split('\t');
        let entry = match (fields.next(), fields.next(), fields.next(), fields.next(), fields.next()) {
            (Some(ctx), Some(col), Some(m), Some(n), None) => {
                match (ctx.parse::<usize>(), column(col), m.parse::<i8>(), n.parse::<i16>()) {
                    (Ok(ctx), Some(col), Ok(m), Ok(n)) if ctx < 1024 => Some(((ctx, col), (m, n))),
                    _ => None,
                }
            }
            _ => None,
        };
        match entry {
            Some(entry) => standard.push(entry),
            None => {
                eprintln!("{}:{}: not ctxIdx<TAB>column<TAB>m<TAB>n: {line}", path.display(), n + 1);
                std::process::exit(2);
            }
        }
    }

    let mut differences: Vec<(usize, usize, (i8, i16), (i8, i16))> = Vec::new();
    let mut init_i_differences: Vec<(usize, Option<(i8, i16)>, (i8, i16))> = Vec::new();
    for &((ctx, col), want) in &standard {
        let have = INIT_ALL[col][ctx];
        if have != want {
            differences.push((ctx, col, have, want));
        }
        if col == 0 && INIT_I[ctx] != Some(want) {
            init_i_differences.push((ctx, INIT_I[ctx], want));
        }
    }

    // The other direction: what the tree fills where the standard says nothing.
    let specified: HashSet<(usize, usize)> = standard.iter().map(|(key, _)| *key).collect();
    let mut unspecified_all: Vec<(usize, usize, (i8, i16))> = Vec::new();
    for (_, index, _) in COLUMNS {
        for ctx in 0..1024 {
            if !specified.contains(&(ctx, index)) && INIT_ALL[index][ctx] != (0, 0) {
                unspecified_all.push((ctx, index, INIT_ALL[index][ctx]));
            }
        }
    }
    let mut unspecified_i: Vec<(usize, (i8, i16))> = Vec::new();
    for (ctx, entry) in INIT_I.iter().enumerate() {
        if let Some(value) = entry {
            if !specified.contains(&(ctx, 0)) {
                unspecified_i.push((ctx, *value));
            }
        }
    }

    let unexpected: Vec<&(usize, usize, (i8, i16), (i8, i16))> =
        differences.iter().filter(|d| !documented(d.0, d.3)).collect();
    let unexpected_i: Vec<&(usize, Option<(i8, i16)>, (i8, i16))> =
        init_i_differences.iter().filter(|d| !documented(d.0, d.2)).collect();

    let empty: Vec<usize> = INIT_I
        .iter()
        .enumerate()
        .filter(|(_, entry)| entry.is_none())
        .map(|(ctx, _)| ctx)
        .collect();

    println!("standard entries: {}", standard.len());
    println!(
        "INIT_ALL: {} slots, INIT_I: {} slots, {} of them filled",
        INIT_ALL.len() * INIT_ALL[0].len(),
        INIT_I.len(),
        INIT_I.len() - empty.len()
    );
    println!(
        "differences: {} ({} documented, {} not)",
        differences.len(),
        differences.len() - unexpected.len(),
        unexpected.len()
    );
    for &(ctx, col, have, want) in &differences {
        println!("  ctxIdx {ctx:4}  {:8}  tree {have:?}  standard {want:?}", COLUMNS[col].2);
    }
    println!(
        "INIT_I entries that disagree with the standard: {} ({} documented, {} not)",
        init_i_differences.len(),
        init_i_differences.len() - unexpected_i.len(),
        unexpected_i.len()
    );
    for &(ctx, have, want) in &init_i_differences {
        println!("  ctxIdx {ctx:4}  INIT_I {have:?}  standard {want:?}");
    }
    println!("INIT_ALL slots the standard leaves out that are not (0, 0): {}", unspecified_all.len());
    for &(ctx, col, have) in &unspecified_all {
        println!("  ctxIdx {ctx:4}  {:8}  tree {have:?}", COLUMNS[col].2);
    }
    println!("INIT_I entries the standard leaves out that are not empty: {}", unspecified_i.len());
    for &(ctx, have) in &unspecified_i {
        println!("  ctxIdx {ctx:4}  INIT_I {have:?}");
    }
    println!(
        "{} of the 1024 contexts INIT_I leaves empty: {}",
        empty.len(),
        ranges(&empty)
    );

    if !unexpected.is_empty()
        || !unexpected_i.is_empty()
        || !unspecified_all.is_empty()
        || !unspecified_i.is_empty()
    {
        std::process::exit(1);
    }
}
