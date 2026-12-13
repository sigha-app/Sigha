//! Benchmark harness: runs xorsat (native XOR and CNF-only ablations), kissat,
//! splr and CryptoMiniSat on the same instances, with a hard per-run timeout,
//! and verifies every SAT model twice: against the formula and against the
//! reference SHA implementation (re-simulation of the planted preimage).

use crate::cdcl;
use crate::dimacs;
use crate::sha;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub struct Case {
    pub name: String,
    pub xfile: String,
    pub cnf: String,
    pub meta: String,
}

pub struct Row {
    pub instance: String,
    pub solver: String,
    pub status: String,
    pub secs: f64,
    pub verified: String,
    pub extra: String,
}

/// Read a model and also report which variables the solver actually assigned, so
/// that a partial model can never be mistaken for a complete one.
fn read_model(path: &str) -> Option<(Vec<bool>, Vec<bool>)> {
    let f = std::fs::File::open(path).ok()?;
    let r = BufReader::new(f);
    let mut nv = 0usize;
    let mut lits: Vec<i32> = Vec::new();
    for line in r.lines() {
        let line = line.ok()?;
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("v ") {
            for tok in rest.split_whitespace() {
                if let Ok(v) = tok.parse::<i32>() { if v != 0 { lits.push(v); } }
            }
        } else if t.starts_with("v") && t.len() > 1 {
            for tok in t[1..].split_whitespace() {
                if let Ok(v) = tok.parse::<i32>() { if v != 0 { lits.push(v); } }
            }
        }
    }
    for &l in &lits { nv = nv.max(l.unsigned_abs() as usize); }
    if lits.is_empty() { return None; }
    let mut m = vec![false; nv + 1];
    let mut seen = vec![false; nv + 1];
    for l in lits {
        m[l.unsigned_abs() as usize] = l > 0;
        seen[l.unsigned_abs() as usize] = true;
    }
    Some((m, seen))
}

fn run_external(bin: &str, args: &[&str], path: &str, timeout: f64, log: &str) -> (String, f64, Option<(Vec<bool>, Vec<bool>)>) {
    run_external_mf(bin, args, path, timeout, log, None)
}

fn run_external_mf(bin: &str, args: &[&str], path: &str, timeout: f64, log: &str, model_file: Option<&str>) -> (String, f64, Option<(Vec<bool>, Vec<bool>)>) {
    let _ = std::fs::remove_file(log);
    let out = match std::fs::File::create(log) { Ok(f) => f, Err(_) => return ("ERROR".into(), 0.0, None) };
    let out2 = out.try_clone().unwrap();
    let t0 = Instant::now();
    let mut child = match Command::new(bin).args(args).arg(path)
        .stdout(Stdio::from(out)).stderr(Stdio::from(out2)).spawn() {
        Ok(c) => c,
        Err(_) => return ("NOBIN".into(), 0.0, None),
    };
    let dl = t0 + Duration::from_millis((timeout * 1000.0) as u64);
    let mut killed = false;
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if Instant::now() >= dl { let _ = child.kill(); let _ = child.wait(); killed = true; break; }
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(_) => break,
        }
    }
    let secs = t0.elapsed().as_secs_f64();
    let txt = std::fs::read_to_string(log).unwrap_or_default();
    let status = if killed { "TIMEOUT".to_string() }
        else if txt.contains("s UNSATISFIABLE") || txt.contains("UNSATISFIABLE") { "UNSAT".to_string() }
        else if txt.contains("s SATISFIABLE") || txt.contains("SATISFIABLE") { "SAT".to_string() }
        else if txt.contains("s UNKNOWN") || txt.contains("INDETERMINATE") { "UNKNOWN".to_string() }
        else { "ERROR".into() };
    let model = if status == "SAT" {
        let mut m = read_model(log);
        if m.is_none() { if let Some(mf) = model_file { m = read_model(mf); } }
        m
    } else { None };
    (status, secs, model)
}

fn verify(model: &Option<(Vec<bool>, Vec<bool>)>, f: &dimacs::Formula, meta: &str) -> String {
    let (m, seen) = match model { Some(x) => (x.0.clone(), x.1.clone()), None => return "-".into() };
    // Evaluate the formula treating unassigned variables as unassigned: a
    // satisfied formula is VALID even when the solver omitted don't-care
    // variables; an unsatisfied clause/row with unassigned vars is INCOMPLETE.
    let asg = |l: i32| -> Option<bool> {
        let v = l.unsigned_abs() as usize;
        if !seen.get(v).copied().unwrap_or(false) { return None; }
        m.get(v).copied().map(|b| if l > 0 { b } else { !b })
    };
    let mut incomplete = false;
    for c in &f.clauses {
        let mut sat = false;
        let mut un = false;
        for &l in c {
            match asg(l) {
                Some(true) => { sat = true; break; }
                Some(false) => {}
                None => un = true,
            }
        }
        if !sat {
            if un { incomplete = true; } else { return "FORMULA-BAD(clause)".into(); }
        }
    }
    for (lits, rhs) in &f.xors {
        let mut p = false;
        let mut un = false;
        for &l in lits {
            match asg(l) {
                Some(b) => p ^= b,
                None => un = true,
            }
        }
        if un { incomplete = true; } else if p != *rhs { return "FORMULA-BAD(xor)".into(); }
    }
    if incomplete { return "INCOMPLETE-MODEL".into(); }
    let mt = match crate::meta::meta_read(meta) { Ok(m) => m, Err(_) => return "no-meta".into() };
    let mut msg = [0u32; 16];
    for (i, &v) in mt.msgvars.iter().enumerate() {
        let bit = match m.get(v as usize) { Some(b) => *b, None => return format!("INCOMPLETE-MODEL(msgvar {})", v) };
        msg[i / 32] |= (bit as u32) << (i % 32);
    }
    let h = crate::meta::config_from_name(&mt.config).0;
    let got = sha::hash_ref(mt.rounds, &msg, &h);
    if got == mt.target { "sha-ok".into() } else { "SHA-BAD".into() }
}

pub fn run_case(c: &Case, solvers: &[String], timeout: f64, rows: &mut Vec<Row>) {
    let f = dimacs::parse(&c.xfile).expect("parse instance");
    for s in solvers {
        let (status, secs, model, extra) = match s.as_str() {
            "xorsat" => {
                let t0 = Instant::now();
                let mut sol = cdcl::Solver::new(f.nvars as usize, f.clauses.clone(), f.xors.clone(), true, 400, true);
                let r = sol.solve(Some(t0 + Duration::from_millis((timeout * 1000.0) as u64)));
                let secs = t0.elapsed().as_secs_f64();
                let (st, m) = match r {
                    Ok(Some(m)) => {
                        let seen: Vec<bool> = (0..m.len()).map(|i| i <= f.nvars as usize).collect();
                        ("SAT", Some((m, seen)))
                    }
                    Ok(None) => ("UNSAT", None),
                    Err(()) => ("TIMEOUT", None),
                };
                (st.to_string(), secs, m, format!("conflicts={} decisions={} xprops={} gaussrows={}", sol.stats.conflicts, sol.stats.decisions, sol.stats.xprops, sol.xor.n_rows))
            }
            "xorsat-cnf" => {
                let (nv, cl) = sha::expand_xors(&sha::Enc { add_dump: None, nvar: f.nvars, clauses: f.clauses.clone(), xors: f.xors.clone(), msg_vars: vec![], rounds: 0, target: [0; 8] });
                let t0 = Instant::now();
                let mut sol = cdcl::Solver::new(nv as usize, cl, Vec::new(), false, 400, false);
                let r = sol.solve(Some(t0 + Duration::from_millis((timeout * 1000.0) as u64)));
                let secs = t0.elapsed().as_secs_f64();
                let (st, m) = match r {
                    Ok(Some(m)) => {
                        let seen: Vec<bool> = (0..m.len()).map(|i| i <= f.nvars as usize).collect();
                        ("SAT", Some((m, seen)))
                    }
                    Ok(None) => ("UNSAT", None),
                    Err(()) => ("TIMEOUT", None),
                };
                (st.to_string(), secs, m, format!("conflicts={} decisions={}", sol.stats.conflicts, sol.stats.decisions))
            }
            "kissat" => {
                let bin = std::env::var("KISSAT").unwrap_or_else(|_| "tools/kissat".into());
                let (s0, t0, m) = run_external(&bin, &["-q"], &c.cnf, timeout, "/tmp/bench_kissat.log");
                (s0, t0, m, String::new())
            }
            "splr" => {
                let bin = std::env::var("SPLR").unwrap_or_else(|_| "splr".into());
                let _ = std::fs::remove_file("/tmp/bench_splr_model.txt");
                let (s0, t0, m) = run_external_mf(&bin, &["-q", "--evo", "0", "-r", "/tmp/bench_splr_model.txt"], &c.cnf, timeout, "/tmp/bench_splr.log", Some("/tmp/bench_splr_model.txt"));
                (s0, t0, m, String::new())
            }
            "cms" => {
                let bin = std::env::var("CMS").unwrap_or_else(|_| "tools/cryptominisat5".into());
                let (s0, t0, m) = run_external(&bin, &["--verb", "1", "--maxnummatrices", "20", "--maxmatrixrows", "8000", "--maxmatrixcols", "30000"], &c.xfile, timeout, "/tmp/bench_cms.log");
                (s0, t0, m, String::new())
            }
            other => { eprintln!("unknown solver {}", other); continue; }
        };
        let v = verify(&model, &f, &c.meta);
        let row = Row { instance: c.name.clone(), solver: s.clone(), status, secs, verified: v, extra };
        println!("{:<24} {:<10} {:<8} {:>7.2}s  {}  {}", row.instance, row.solver, row.status, row.secs, row.verified, row.extra);
        rows.push(row);
    }
}

pub fn write_csv(path: &str, rows: &[Row]) {
    let mut f = std::fs::File::create(path).expect("csv");
    writeln!(f, "instance,solver,status,seconds,verified,extra").ok();
    for r in rows {
        writeln!(f, "{},{},{},{:.3},{},{}", r.instance, r.solver, r.status, r.secs, r.verified, r.extra.replace(',', ";")).ok();
    }
}

#[cfg(test)]
mod review_tests {
    use super::*;
    fn formula(clauses: Vec<Vec<i32>>, xors: Vec<(Vec<i32>, bool)>) -> dimacs::Formula {
        dimacs::Formula { nvars: 4, clauses, xors }
    }
    #[test]
    fn satisfied_model_with_missing_vars_is_not_flagged() {
        let f = formula(vec![vec![1, 2]], vec![]);
        let model = Some((vec![false, true, false, false, false], vec![false, true, true, false, false]));
        assert_eq!(verify(&model, &f, "/nonexistent.meta"), "no-meta");
    }
    #[test]
    fn unsatisfied_clause_is_rejected() {
        let f = formula(vec![vec![1, 2]], vec![]);
        let model = Some((vec![false; 5], vec![false, true, true, false, false]));
        assert_eq!(verify(&model, &f, "/nonexistent.meta"), "FORMULA-BAD(clause)");
    }
    #[test]
    fn needed_unassigned_var_is_incomplete() {
        let f = formula(vec![vec![3]], vec![]);
        let model = Some((vec![false; 5], vec![false, true, true, false, false]));
        assert_eq!(verify(&model, &f, "/nonexistent.meta"), "INCOMPLETE-MODEL");
    }
    #[test]
    fn short_model_is_incomplete() {
        let f = formula(vec![vec![4]], vec![]);
        let model = Some((vec![false, false], vec![false, true]));
        assert_eq!(verify(&model, &f, "/nonexistent.meta"), "INCOMPLETE-MODEL");
    }
}
