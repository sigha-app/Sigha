//! DIMACS parser: plain CNF plus native XOR lines.
//!
//! `x l1 l2 ... 0` means XOR of the literals = true (CryptoMiniSat convention).

use std::io::{BufRead, BufReader};

pub struct Formula {
    pub nvars: u32,
    pub clauses: Vec<Vec<i32>>,
    pub xors: Vec<(Vec<i32>, bool)>,
}

pub fn parse(path: &str) -> Result<Formula, String> {
    let f = std::fs::File::open(path).map_err(|e| format!("open {}: {}", path, e))?;
    let r = BufReader::new(f);
    let mut nvars = 0u32;
    let mut clauses = Vec::new();
    let mut xors = Vec::new();
    let mut header = false;
    for (ln, line) in r.lines().enumerate() {
        let line = line.map_err(|e| format!("read: {}", e))?;
        let t = line.trim();
        if t.is_empty() || t.starts_with('c') || t.starts_with('%') { continue; }
        if t.starts_with('p') {
            let mut it = t.split_whitespace();
            let _ = it.next();
            let _ = it.next();
            nvars = it.next().and_then(|x| x.parse().ok()).ok_or("bad p line")?;
            header = true;
            continue;
        }
        if !header { return Err(format!("line {}: clause before header", ln + 1)); }
        if let Some(rest) = t.strip_prefix('x') {
            let mut lits = Vec::new();
            for tok in rest.split_whitespace() {
                let v: i32 = tok.parse().map_err(|_| format!("line {}: bad literal {:?}", ln + 1, tok))?;
                if v == 0 { break; }
                lits.push(v);
            }
            if lits.is_empty() { return Err(format!("line {}: empty XOR", ln + 1)); }
            xors.push((lits, true));
        } else {
            let mut lits = Vec::new();
            let mut closed = false;
            for tok in t.split_whitespace() {
                let v: i32 = tok.parse().map_err(|_| format!("line {}: bad literal {:?}", ln + 1, tok))?;
                if v == 0 { closed = true; break; }
                lits.push(v);
            }
            if !closed { return Err(format!("line {}: clause not terminated", ln + 1)); }
            clauses.push(lits);
        }
    }
    Ok(Formula { nvars, clauses, xors })
}
