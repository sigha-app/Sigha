//! xorsat: a from-scratch CDCL SAT solver with native XOR constraints and
//! Gauss-Jordan elimination, plus the SHA-256 reduced-round encoder used to
//! benchmark it. std only, no external crates.

#![allow(unused_variables, unused_mut)]
#![allow(clippy::all)]

use sigha_xorsat::meta::{config_from_name, meta_read, meta_write};
use sigha_xorsat::{bench, cdcl, dimacs, sha};

use std::time::{Duration, Instant};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn msg(&mut self) -> [u32; 16] {
        let mut m = [0u32; 16];
        for w in m.iter_mut() { *w = self.next() as u32; }
        m
    }
}

fn cmd_gen(args: &[String]) {
    let get = |flag: &str| -> Option<String> {
        args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone())
    };
    let out = get("--out").unwrap_or_else(|| "inst".to_string());
    let rounds: Vec<usize> = get("--rounds").unwrap_or_else(|| "17,18,19,20".into())
        .split(',').filter_map(|x| x.parse().ok()).collect();
    let cfgs: Vec<String> = get("--config").unwrap_or_else(|| "base".into()).split(',').map(|s| s.to_string()).collect();
    let seed: u64 = get("--seed").map(|s| u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap_or(0xC0FFEE)).unwrap_or(0xC0FFEE);
    std::fs::create_dir_all(&out).ok();
    assert!(sha::sha256_known_vector(), "SHA-256 known-answer test failed");
    println!("sha256 known-answer test: OK");
    for cfgname in &cfgs {
        let (h, cname) = config_from_name(cfgname);
        for &r in &rounds {
            let mut rng = Rng(seed);
            let msg = rng.msg();
            let target = sha::hash_ref(r, &msg, &h);
            let t0 = Instant::now();
            let e = sha::encode(r, &target, &h);
            let enc_ms = t0.elapsed().as_secs_f64() * 1000.0;
            // native XOR version (what xorsat and CryptoMiniSat read)
            let base = format!("{}/{}_{}", out, cname.replace(':', "_"), r);
            sha::write_dimacs(std::path::Path::new(&format!("{}.x.cnf", base)), e.nvar, &e.clauses, &e.xors).unwrap();
            meta_write(std::path::Path::new(&format!("{}.meta", base)), &e, &msg, &cname).unwrap();
            // pure-CNF version (what CDCL-only solvers read)
            let (nvar2, clauses2) = sha::expand_xors(&e);
            sha::write_dimacs(std::path::Path::new(&format!("{}.cnf", base)), nvar2, &clauses2, &[]).unwrap();
            let mut hist = std::collections::BTreeMap::new();
            for (l, _) in &e.xors { let b = l.len().min(20); *hist.entry(b).or_insert(0usize) += 1; }
            println!("{:<12} r={:<3} vars={:<7} clauses={:<7} xors={:<6} cnf-vars={:<7} enc={:.0}ms",
                cname, r, e.nvar, e.clauses.len(), e.xors.len(), nvar2, enc_ms);
            let hs: Vec<String> = hist.iter().map(|(k, v)| format!("{}:{}", k, v)).collect();
            println!("    xor len hist (len>=20 bucketed): {}", hs.join(" "));
        }
    }
}

fn cmd_bench(args: &[String]) {
    let get = |flag: &str| -> Option<String> { args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone()) };
    let insts: Vec<String> = get("--inst").expect("--inst").split(',').map(|s| s.to_string()).collect();
    let solvers: Vec<String> = get("--solvers").unwrap_or_else(|| "xorsat,kissat,splr,cms".into()).split(',').map(|s| s.to_string()).collect();
    let timeout: f64 = get("--timeout").map(|s| s.parse().unwrap_or(60.0)).unwrap_or(60.0);
    let csv = get("--csv").unwrap_or_else(|| "out/results.csv".into());
    if let Some(dir) = std::path::Path::new(&csv).parent() { std::fs::create_dir_all(dir).ok(); }
    let fresh = !std::path::Path::new(&csv).exists();
    let mut f = std::fs::OpenOptions::new().create(true).append(true).open(&csv).expect("csv");
    if fresh { use std::io::Write; writeln!(f, "instance,solver,status,seconds,verified,extra").ok(); }
    for inst in &insts {
        let c = bench::Case {
            name: std::path::Path::new(inst).file_name().map(|x| x.to_string_lossy().to_string()).unwrap_or_else(|| inst.clone()),
            xfile: format!("{}.x.cnf", inst),
            cnf: format!("{}.cnf", inst),
            meta: format!("{}.meta", inst),
        };
        let mut rows = Vec::new();
        bench::run_case(&c, &solvers, timeout, &mut rows);
        for r in &rows {
            use std::io::Write;
            writeln!(f, "{},{},{},{:.3},{},{}", r.instance, r.solver, r.status, r.secs, r.verified, r.extra.replace(',', ";")).ok();
            println!("{:<24} {:<10} {:<8} {:>7.2}s  {}", r.instance, r.solver, r.status, r.secs, r.verified);
        }
        { use std::io::Write; f.flush().ok(); }
    }
}

fn cmd_solve(args: &[String]) {
    let get = |flag: &str| -> Option<String> { args.windows(2).find(|w| w[0] == flag).map(|w| w[1].clone()) };
    let file = get("--file").expect("--file required");
    let timeout: f64 = get("--timeout").map(|s| s.parse().unwrap_or(60.0)).unwrap_or(60.0);
    let no_xor = args.iter().any(|a| a == "--no-xor");
    let maxrow: usize = get("--max-row-len").map(|s| s.parse().unwrap_or(400)).unwrap_or(400);
    let meta_path = get("--meta");
    let t_parse = Instant::now();
    let mut f = dimacs::parse(&file).expect("parse");
    let parse_ms = t_parse.elapsed().as_secs_f64() * 1000.0;
    let mut xors = f.xors.clone();
    let mut nvar = f.nvars;
    if no_xor && !xors.is_empty() {
        // ablation: same constraints, expanded to CNF, no native XOR engine
        let enc = sha::Enc { add_dump: None, nvar, clauses: f.clauses.clone(), xors: xors.clone(), msg_vars: vec![], rounds: 0, target: [0; 8] };
        let (nv, cl) = sha::expand_xors(&enc);
        nvar = nv;
        let mut s = cdcl::Solver::new(nvar as usize, cl, Vec::new(), false, maxrow, false);
        run_and_report(&mut s, timeout, &file, meta_path.as_deref(), parse_ms, f.clauses.len(), xors.len());
        return;
    }
    // Optional: expand short XOR rows into plain clauses (no aux vars) and keep the
    // long ones native. XS_XOR_EXPAND_MAXLEN=k expands rows of length 2..=k.
    if let Ok(k) = std::env::var("XS_XOR_EXPAND_MAXLEN") {
        if let Ok(kmax) = k.parse::<usize>() {
            if kmax >= 2 && !xors.is_empty() {
                let mut keep = Vec::new();
                let mut added = 0usize;
                for (lits, rhs) in xors.drain(..) {
                    if lits.len() >= 2 && lits.len() <= kmax {
                        let mut ls = lits.clone();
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
    if let Some(mp) = meta_path.as_deref() { if let Ok(m) = meta_read(mp) { s.set_msg_vars(&m.msgvars); } }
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
    run_and_report(&mut s, timeout, &file, meta_path.as_deref(), parse_ms, f.clauses.len(), xors.len());
    xors.clear();
}

fn dump_model(path: &str, m: &[bool]) {
    use std::io::Write;
    if let Ok(mut f) = std::fs::File::create(path) {
        writeln!(f, "s SATISFIABLE").ok();
        let mut buf = String::from("v");
        for v in 1..m.len() {
            buf.push(' ');
            buf.push_str(&format!("{}", if m[v] { v as i32 } else { -(v as i32) }));
            if buf.len() > 100 { buf.push('\n'); writeln!(f, "{}", buf).ok(); buf = String::from("v"); }
        }
        buf.push_str(" 0");
        writeln!(f, "{}", buf).ok();
    }
}

fn run_and_report(s: &mut cdcl::Solver, timeout: f64, file: &str, meta: Option<&str>, parse_ms: f64, nclauses: usize, nxors: usize) {
    let t0 = Instant::now();
    let deadline = Some(t0 + Duration::from_millis((timeout * 1000.0) as u64));
    let res = s.solve(deadline);
    let secs = t0.elapsed().as_secs_f64();
    let (status, mut model) = match res {
        Ok(Some(m)) => ("SAT", Some(m)),
        Ok(None) => ("UNSAT", None),
        Err(()) => ("TIMEOUT", None),
    };
    let mut verified = String::from("-");
    s.proof_finish(status == "UNSAT");
    let model_dump: Option<Vec<bool>> = model.clone();
    if let Some(m) = model.take() {
        if let Some(mp) = meta {
            if let Ok(mt) = meta_read(mp) {
                let mut msg = [0u32; 16];
                for (i, &v) in mt.msgvars.iter().enumerate() { msg[i / 32] |= (m[v as usize] as u32) << (i % 32); }
                let h = config_from_name(&mt.config).0;
                let got = sha::hash_ref(mt.rounds, &msg, &h);
                verified = if got == mt.target { "sha-ok".into() } else { format!("SHA-BAD({:08x} vs {:08x})", got[0], mt.target[0]) };
            }
        } else {
            verified = "unchecked".into();
        }
    }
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
}

// ---------------------------------------------------------------- selftest

fn brute_force(nv: u32, clauses: &[Vec<i32>], xors: &[(Vec<i32>, bool)]) -> Option<Vec<bool>> {
    // guard: exhaustive 2^nv enumeration is only meaningful for small nv
    if nv >= 32 {
        return None;
    }
    let mut val = vec![false; nv as usize + 1];
    for m in 0u64..(1u64 << nv) {
        for v in 1..=nv as usize { val[v] = (m >> (v - 1)) & 1 == 1; }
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
                let s = if rng.next() % 2 == 0 { 1 } else { -1 };
                c.push(s * v);
            }
            clauses.push(c);
        }
        let bf = brute_force(nv, &clauses, &[]);
        let mut s = cdcl::Solver::new(nv as usize, clauses.clone(), vec![], false, 400, false);
        let res = s.solve(Some(Instant::now() + Duration::from_secs(20)));
        match (res, bf) {
            (Ok(Some(m)), Some(_)) => { if let Err(e) = sha::check_model(nv, &clauses, &[], &m) { println!("FAIL cnf {} model: {}", t, e); bad += 1; } }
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
                let s = if rng.next() % 2 == 0 { 1 } else { -1 };
                lits.push(s * v);
            }
            xors.push((lits, rng.next() % 2 == 0));
        }
        let mut clauses = Vec::new();
        for _ in 0..(nv as usize) {
            let mut c = Vec::new();
            for _ in 0..3 {
                let v = 1 + (rng.next() % nv as u64) as i32;
                let s = if rng.next() % 2 == 0 { 1 } else { -1 };
                c.push(s * v);
            }
            clauses.push(c);
        }
        let bf = brute_force(nv, &clauses, &xors);
        let mut s = cdcl::Solver::new(nv as usize, clauses.clone(), xors.clone(), true, 400, true);
        let res = s.solve(Some(Instant::now() + Duration::from_secs(20)));
        match (res, bf) {
            (Ok(Some(m)), Some(_)) => {
                if let Err(e) = sha::check_model(nv, &clauses, &xors, &m) { println!("FAIL xor {} model: {}", t, e); bad2 += 1; }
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
    let mut f = dimacs::parse(&file).expect("parse");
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
    if let Some(op) = get("--out") { std::fs::write(&op, &keep).ok(); }
    println!("rup: {} checked, {} verified, {} dropped", total, passed, total - passed);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 { eprintln!("usage: xorsat gen|solve ..."); std::process::exit(2); }
    match args[1].as_str() {
        "gen" => cmd_gen(&args[2..]),
        "solve" => cmd_solve(&args[2..]),
        "selftest" => cmd_selftest(&args[2..]),
        "bench" => cmd_bench(&args[2..]),
        "rup" => cmd_rup(&args[2..]),
        _ => { eprintln!("unknown command {}", args[1]); std::process::exit(2); }
    }
}
