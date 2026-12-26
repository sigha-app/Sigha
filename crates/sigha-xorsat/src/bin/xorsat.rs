//! xorsat: a from-scratch CDCL SAT solver with native XOR constraints and
//! Gauss-Jordan elimination. std only, no external crates.

use sigha_xorsat::{cdcl, dimacs};

use std::time::{Duration, Instant};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

fn cmd_solve(args: &[String]) {
    let get = |flag: &str| -> Option<String> { args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone()) };
    let file = get("--file").expect("--file required");
    let timeout: f64 = get("--timeout").map(|s| s.parse().unwrap_or(60.0)).unwrap_or(60.0);
    let maxrow: usize = get("--max-row-len").map(|s| s.parse().unwrap_or(400)).unwrap_or(400);
    let t_parse = Instant::now();
    let mut f = dimacs::parse(&file).expect("parse");
    let parse_ms = t_parse.elapsed().as_secs_f64() * 1000.0;
    let mut xors = f.xors.clone();
    let nvar = f.nvars;
    // Optional: expand short XOR rows into plain clauses (no aux vars) and keep the
    // long ones native. XS_XOR_EXPAND_MAXLEN=k expands rows of length 2..=k.
    if let Ok(k) = std::env::var("XS_XOR_EXPAND_MAXLEN") {
        if let Ok(kmax) = k.parse::<usize>() {
            if kmax >= 2 && !xors.is_empty() {
                let mut keep = Vec::new();
                let mut added = 0usize;
                for (lits, rhs) in xors.drain(..) {
                    if lits.len() >= 2 && lits.len() <= kmax {
                        let mut ls = lits;
                        if !rhs { ls[0] = -ls[0]; }
                        let n = ls.len();
                        for mask in 0u32..(1u32 << n) {
                            if mask.count_ones() % 2 != 0 { continue; }
                            let cl: Vec<i32> = (0..n).map(|i| if mask >> i & 1 == 1 { -ls[i] } else { ls[i] }).collect();
                            f.clauses.push(cl); added += 1;
                        }
                    } else { keep.push((lits, rhs)); }
                }
                xors = keep;
                eprintln!("c expanded short xors (len<={}) into {} clauses, {} rows left native", kmax, added, xors.len());
            }
        }
    }
    let t_build = Instant::now();
    let keep_orig = !args.iter().any(|a| a == "--no-orig-rows");
    let proof_path = std::env::var("XS_DRAT").ok();
    let mut s = cdcl::Solver::new(nvar as usize, f.clauses.clone(), xors.clone(), !xors.is_empty(), maxrow, keep_orig);
    if let Some(pp) = proof_path.as_ref() {
        // Proof logging covers learnt clauses and deletions. Preprocessing rewrites
        // clauses without proof steps, so it is off in proof mode.
        s.p.bve = false; s.p.subst = false;
        s.open_proof(pp);
    }
    let build_ms = t_build.elapsed().as_secs_f64() * 1000.0;
    eprintln!("xor: input={} rows={} units={} bin={} sum_len={} max_len={} gauss_build={:.0}ms",
        s.xor.n_input, s.xor.n_rows, s.xor.n_units, s.xor.n_bin, s.xor.sum_len, s.xor.max_len, build_ms);
    if let Ok(tp) = std::env::var("XS_LEMMA_TABLE") {
        if let Ok(txt) = std::fs::read_to_string(&tp) {
            let mut cnt = 0usize;
            for line in txt.lines() {
                let lits: Vec<cdcl::Lit> = line.split_whitespace()
                    .filter_map(|t| t.parse::<i32>().ok())
                    .map(|i| { let v = i.unsigned_abs(); if i > 0 { 2 * v } else { 2 * v + 1 } })
                    .collect();
                if !lits.is_empty() { s.add_clause_initial(lits); cnt += 1; }
            }
            eprintln!("c lemma table preloaded: {} clauses from {}", cnt, tp);
        }
    }
    run_and_report(&mut s, timeout, &file, parse_ms, f.clauses.len(), xors.len());
    xors.clear();
}

fn dump_model(path: &str, m: &[bool]) {
    use std::io::Write;
    if let Ok(mut f) = std::fs::File::create(path) {
        writeln!(f, "s SATISFIABLE").ok();
        let mut buf = String::from("v");
        for (v, &set) in m.iter().enumerate().skip(1) {
            buf.push(' ');
            buf.push_str(&format!("{}", if set { v as i32 } else { -(v as i32) }));
            if buf.len() > 100 { buf.push('\n'); writeln!(f, "{}", buf).ok(); buf = String::from("v"); }
        }
        buf.push_str(" 0");
        writeln!(f, "{}", buf).ok();
    }
}

fn run_and_report(s: &mut cdcl::Solver, timeout: f64, file: &str, parse_ms: f64, nclauses: usize, nxors: usize) {
    let t0 = Instant::now();
    let deadline = Some(t0 + Duration::from_millis((timeout * 1000.0) as u64));
    let res = s.solve(deadline);
    let secs = t0.elapsed().as_secs_f64();
    let (status, model) = match res {
        Ok(Some(m)) => ("SAT", Some(m)),
        Ok(None) => ("UNSAT", None),
        Err(_) => ("TIMEOUT", None),
    };
    let verified = if model.is_some() { "unchecked" } else { "-" };
    s.proof_finish(status == "UNSAT");
    let model_dump: Option<Vec<bool>> = model;
    if let Ok(dp) = std::env::var("XORSAT_DUMP_ACT") { s.dump_activity(&dp); }
    if let Ok(dp) = std::env::var("XORSAT_DUMP_LEMMAS") {
        let maxlen: usize = std::env::var("XS_LEMMA_MAXLEN").ok().and_then(|v| v.parse().ok()).unwrap_or(8);
        let maxlbd: u32 = std::env::var("XS_LEMMA_MAXLBD").ok().and_then(|v| v.parse().ok()).unwrap_or(4);
        s.dump_lemmas(&dp, maxlen, maxlbd);
    }
    println!("s {:?} {:.3}s conflicts={} decisions={} props={} xprops={} learnts={} restarts={} parse={:.0}ms",
        status, secs, s.stats.conflicts, s.stats.decisions, s.stats.propagations, s.stats.xprops, s.stats.learnts, s.stats.restarts, parse_ms);
    eprintln!("c switches={} rephases={} reduced={} vivified={} strengthened={} eliminated={}", s.stats.mode_switches, s.stats.rephases, s.stats.reduced, s.stats.vivified, s.stats.viv_strengthened, s.stats.eliminated);
    println!("v {} {} clauses={} xors={} model={}", status, verified, nclauses, nxors, if status == "SAT" { "present" } else { "none" });
    if let Ok(dp) = std::env::var("XORSAT_DUMP_MODEL") {
        if let Some(m) = model_dump.as_ref() { dump_model(&dp, m); }
    }
    let _ = file;
}

// ---------------------------------------------------------------- selftest

fn brute_force(nv: u32, clauses: &[Vec<i32>], xors: &[(Vec<i32>, bool)]) -> Option<Vec<bool>> {
    // guard: exhaustive 2^nv enumeration is only meaningful for small nv
    if nv >= 32 {
        return None;
    }
    let mut val = vec![false; nv as usize + 1];
    for m in 0u64..(1u64 << nv) {
        for (v, slot) in val.iter_mut().enumerate().skip(1).take(nv as usize) { *slot = (m >> (v - 1)) & 1 == 1; }
        let mut ok = true;
        for c in clauses {
            let mut sat = false;
            for &l in c { if (l > 0) == val[l.unsigned_abs() as usize] { sat = true; break; } }
            if !sat { ok = false; break; }
        }
        if !ok { continue; }
        for (lits, rhs) in xors {
            let mut p = false;
            for &l in lits { p ^= if l > 0 { val[l as usize] } else { !val[(-l) as usize] }; }
            if p != *rhs { ok = false; break; }
        }
        if ok { return Some(val); }
    }
    None
}

/// A model is a model when every clause and every XOR row is satisfied by it.
fn check_model(clauses: &[Vec<i32>], xors: &[(Vec<i32>, bool)], m: &[bool]) -> Result<(), String> {
    for (i, c) in clauses.iter().enumerate() {
        if !c.iter().any(|&l| (l > 0) == m[l.unsigned_abs() as usize]) {
            return Err(format!("clause {} is not satisfied", i));
        }
    }
    for (i, (lits, rhs)) in xors.iter().enumerate() {
        let mut p = false;
        for &l in lits { p ^= if l > 0 { m[l as usize] } else { !m[(-l) as usize] }; }
        if p != *rhs { return Err(format!("xor row {} is not satisfied", i)); }
    }
    Ok(())
}

fn cmd_selftest(args: &[String]) {
    let get = |flag: &str| -> Option<String> { args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone()) };
    let n_inst: usize = get("--n").map(|s| s.parse().unwrap_or(200)).unwrap_or(200);
    let seed0: u64 = get("--seed").map(|s| s.parse().unwrap_or(12345)).unwrap_or(12345);
    let mut rng = Rng(seed0);
    let mut bad = 0;
    // 1) pure random 3-SAT, checked against brute force
    for t in 0..n_inst {
        let nv: u32 = 10 + (rng.next() % 6) as u32; // 10..15
        let m: usize = (nv as usize) * 4;
        let mut clauses = Vec::new();
        for _ in 0..m {
            let mut c = Vec::new();
            for _ in 0..3 {
                let v = 1 + (rng.next() % nv as u64) as i32;
                let s = if rng.next().is_multiple_of(2) { 1 } else { -1 };
                c.push(s * v);
            }
            clauses.push(c);
        }
        let bf = brute_force(nv, &clauses, &[]);
        let mut s = cdcl::Solver::new(nv as usize, clauses.clone(), vec![], false, 400, false);
        let res = s.solve(Some(Instant::now() + Duration::from_secs(20)));
        match (res, bf) {
            (Ok(Some(m)), Some(_)) => { if let Err(e) = check_model(&clauses, &[], &m) { println!("FAIL cnf {} model: {}", t, e); bad += 1; } }
            (Ok(None), None) => {}
            (r, b) => { println!("FAIL cnf {} mismatch solver={:?} brute={}", t, r.map(|x| x.is_some()), b.is_some()); bad += 1; }
        }
    }
    println!("cnf random 3-SAT: {} instances, {} failures", n_inst, bad);
    // 2) random XOR systems + clauses, checked against brute force
    let mut bad2 = 0;
    for t in 0..n_inst {
        let nv: u32 = 10 + (rng.next() % 4) as u32;
        let nx = 3 + (rng.next() % 6) as usize;
        let mut xors: Vec<(Vec<i32>, bool)> = Vec::new();
        for _ in 0..nx {
            let k = 2 + (rng.next() % 4) as usize;
            let mut lits = Vec::new();
            for _ in 0..k {
                let v = 1 + (rng.next() % nv as u64) as i32;
                let s = if rng.next().is_multiple_of(2) { 1 } else { -1 };
                lits.push(s * v);
            }
            xors.push((lits, rng.next().is_multiple_of(2)));
        }
        let mut clauses = Vec::new();
        for _ in 0..(nv as usize) {
            let mut c = Vec::new();
            for _ in 0..3 {
                let v = 1 + (rng.next() % nv as u64) as i32;
                let s = if rng.next().is_multiple_of(2) { 1 } else { -1 };
                c.push(s * v);
            }
            clauses.push(c);
        }
        let bf = brute_force(nv, &clauses, &xors);
        let mut s = cdcl::Solver::new(nv as usize, clauses.clone(), xors.clone(), true, 400, true);
        let res = s.solve(Some(Instant::now() + Duration::from_secs(20)));
        match (res, bf) {
            (Ok(Some(m)), Some(_)) => {
                if let Err(e) = check_model(&clauses, &xors, &m) { println!("FAIL xor {} model: {}", t, e); bad2 += 1; }
            }
            (Ok(None), None) => {}
            (r, b) => { println!("FAIL xor {} mismatch solver={:?} brute={}", t, r.map(|x| x.is_some()), b.is_some()); bad2 += 1; }
        }
    }
    println!("xor random systems: {} instances, {} failures", n_inst, bad2);
    if bad + bad2 > 0 { std::process::exit(1); }
}

fn cmd_rup(args: &[String]) {
    let get = |flag: &str| -> Option<String> { args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone()) };
    let file = get("--file").expect("--file required");
    let lemmas = get("--lemmas").expect("--lemmas required");
    let f = dimacs::parse(&file).expect("parse");
    let mut s = cdcl::Solver::new(f.nvars as usize, f.clauses.clone(), f.xors.clone(), !f.xors.is_empty(), 400, true);
    if !s.propagate_level0() { eprintln!("formula unsat at level 0"); }
    let txt = std::fs::read_to_string(&lemmas).unwrap_or_default();
    let (mut total, mut passed) = (0usize, 0usize);
    let mut keep = String::new();
    for line in txt.lines() {
        let lits: Vec<cdcl::Lit> = line.split_whitespace()
            .filter_map(|t| t.parse::<i32>().ok())
            .map(|i| { let v = i.unsigned_abs(); if i > 0 { 2 * v } else { 2 * v + 1 } })
            .collect();
        if lits.is_empty() { continue; }
        total += 1;
        if s.rup_check(&lits) { passed += 1; keep.push_str(line); keep.push('\n'); }
    }
    if let Some(op) = get("--out") {
        // The file is what the run was asked for: a `rup --out` that did not write it is a
        // run that failed, not a run that finished. The error goes to stderr and the exit
        // code says so, because a caller that pipes the output reads the code.
        if let Err(why) = std::fs::write(&op, &keep) {
            eprintln!("xorsat: the verified lemmas were not written to {op}: {why}");
            std::process::exit(1);
        }
    }
    println!("rup: {} checked, {} verified, {} dropped", total, passed, total - passed);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 { eprintln!("usage: xorsat solve|selftest|rup ..."); std::process::exit(2); }
    match args[1].as_str() {
        "solve" => cmd_solve(&args[2..]),
        "selftest" => cmd_selftest(&args[2..]),
        "rup" => cmd_rup(&args[2..]),
        _ => { eprintln!("unknown command {}", args[1]); std::process::exit(2); }
    }
}
