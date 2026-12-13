//! CDCL core (v2): flat clause arena, binary clauses inlined in watch lists,
//! focused/stable mode switching (VMTF + glucose EMA restarts / VSIDS +
//! reluctant doubling), target/best phases with rephasing, recursive clause
//! minimization, tiered clause-database reduction, optional native XOR layer.
//!
//! Literals are u32: 2*var + sign (var is 1-based, sign 1 = negative).

use crate::xor::{RowState, XorEngine};
use std::time::Instant;

#[inline(always)] fn tsc() -> u64 { #[cfg(all(feature = "prof", target_arch = "x86_64"))] unsafe { core::arch::x86_64::_rdtsc() } #[cfg(not(all(feature = "prof", target_arch = "x86_64")))] { 0 } }
macro_rules! tp { ($s:ident, $i:expr, $e:expr) => {{
    #[cfg(feature = "prof")] { let t = tsc(); let r = $e; $s.pc[$i] += tsc() - t; r }
    #[cfg(not(feature = "prof"))] { $e }
}}; }
pub type Lit = u32;
const NONE: u32 = u32::MAX;
const BIN: u32 = 0x8000_0000;
const XREASON: u32 = 0x8000_0000;
const HDR: usize = 3;

#[inline] fn var(l: Lit) -> usize { (l >> 1) as usize }
#[inline] fn lit_of(i: i32) -> Lit { let v = i.unsigned_abs(); if i > 0 { 2 * v } else { 2 * v + 1 } }
#[inline] fn to_i32(l: Lit) -> i32 { let v = (l >> 1) as i32; if l & 1 == 0 { v } else { -v } }

#[derive(Clone, Copy)]
struct Watch { blocker: Lit, cref: u32 }

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Confl { Clause(u32), Xor(u32) }

pub struct Stats {
    pub decisions: u64,
    pub propagations: u64,
    pub conflicts: u64,
    pub learnts: u64,
    pub restarts: u64,
    pub xprops: u64,
    pub reduced: u64,
    pub max_learnt_len: usize,
    pub vivified: u64,
    pub viv_strengthened: u64,
    pub eliminated: u64,
    pub subsumed: u64,
    pub rephases: u64,
    pub mode_switches: u64,
}

#[derive(Clone, Debug)]
pub struct Params {
    pub verbose: bool,
    pub init_phase: bool,
    pub stable: bool,          // allow stable mode
    pub focused_only: bool,
    pub restart_margin: f64,   // focused restart threshold
    pub fast_alpha: f64,
    pub slow_alpha: f64,
    pub reduce_int: f64,
    pub reduce_frac: f64,
    pub tier1: u32,
    pub tier2: u32,
    pub tier2s: u32,
    pub rephase_int: u64,
    pub reluctant: u64,
    pub vsids_decay: f64,
    pub mode_init: u64,
    pub minimize: bool,
    pub min_xor_skip: bool,
    pub min_maxlen: usize,
    pub bump_nosort: bool,
    pub vivify: bool,
    pub viv_int: u64,
    pub bve: bool,
    pub subst: bool,
    pub bve_occ: usize,
    pub bve_clause_lim: usize,
    pub trail_reuse: bool,
    pub seed: u64,
}

fn envf(name: &str, d: f64) -> f64 { std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(d) }
fn envb(name: &str, d: bool) -> bool { std::env::var(name).ok().map(|s| s == "1" || s == "true").unwrap_or(d) }

impl Params {
    pub fn from_env() -> Params {
        Params {
            verbose: envb("XS_VERBOSE", false),
            init_phase: envb("XS_INIT_PHASE", true),
            stable: envb("XS_STABLE", true),
            focused_only: envb("XS_FOCUSED_ONLY", false),
            restart_margin: envf("XS_RESTART_MARGIN", 1.10),
            fast_alpha: envf("XS_FAST_ALPHA", 1.0 / 33.0),
            slow_alpha: envf("XS_SLOW_ALPHA", 1e-5),
            reduce_int: envf("XS_REDUCE_INT", 1000.0),
            reduce_frac: envf("XS_REDUCE_FRAC", 0.75),
            tier1: envf("XS_TIER1", 2.0) as u32,
            tier2: envf("XS_TIER2", 4.0) as u32,
            tier2s: envf("XS_TIER2S", 17.0) as u32,
            rephase_int: envf("XS_REPHASE_INT", 1000.0) as u64,
            reluctant: envf("XS_RELUCTANT", 1024.0) as u64,
            vsids_decay: envf("XS_VSIDS_DECAY", 0.95),
            mode_init: envf("XS_MODE_INIT", 1000.0) as u64,
            minimize: envb("XS_MINIMIZE", true),
            min_xor_skip: envb("XS_MIN_XOR_SKIP", false),
            min_maxlen: std::env::var("XS_MIN_MAXLEN").ok().and_then(|v| v.parse().ok()).unwrap_or(64),
            bump_nosort: envb("XS_BUMP_NOSORT", false),
            vivify: envb("XS_VIVIFY", false),
            viv_int: envf("XS_VIV_INT", 20000.0) as u64,
            bve: envb("XS_BVE", true),
            subst: envb("XS_SUBST", true),
            bve_occ: envf("XS_BVE_OCC", 16.0) as usize,
            bve_clause_lim: envf("XS_BVE_CLAUSE_LIM", 100.0) as usize,
            trail_reuse: envb("XS_TRAIL_REUSE", true),
            seed: envf("XS_SEED", 1.0) as u64,
        }
    }
}

struct Ema { alpha: f64, biased: f64, exp: f64, beta: f64 }
impl Ema {
    fn new(alpha: f64) -> Ema { Ema { alpha, biased: 0.0, exp: 1.0, beta: 1.0 - alpha } }
    #[inline] fn update(&mut self, x: f64) {
        self.biased += self.alpha * (x - self.biased);
        self.exp *= self.beta;
    }
    #[inline] fn value(&self) -> f64 { let d = 1.0 - self.exp; if d <= 0.0 { 0.0 } else { self.biased / d } }
}

pub struct Solver {
    pub nvars: usize,
    pub arena: Vec<u32>,
    // Flat watch arena: the watch list of literal l is
    // watchers[wbegin[l]..wend[l]]. Appending to a list that is not at the tail
    // relocates it to the tail (order preserved), so a list is always one
    // contiguous read and the hot propagation loop never chases a pointer.
    watchers: Vec<Watch>,
    wbegin: Vec<u32>,
    wend: Vec<u32>,
    wcap: Vec<u32>,
    wgarbage: usize,
    pub assigns: Vec<i8>, // by var (xor engine view)
    pub trace_vars: Vec<u32>,
    pub trace_out: Option<std::io::BufWriter<std::fs::File>>,
    pub trace_stride: u64,
    pub trace_max: u64,
    pub trace_iter: u64,
    pub trace_samples: u64,
    xor_conf: Option<u32>,
    msg_var: Vec<bool>,
    msg_scale: f64,
    msg_last: bool,
    msg_active: bool,
    undec_nonmsg: i64,
    vals: Vec<i8>,        // by lit
    level: Vec<u32>,
    reason: Vec<u32>,
    pub trail: Vec<Lit>,
    trail_lim: Vec<usize>,
    qhead: usize,
    pub ok: bool,
    pub xor: XorEngine,
    use_xor: bool,
    pub stats: Stats,
    pub p: Params,
    keep_short: usize,
    proof: Option<std::io::BufWriter<std::fs::File>>,
    // clause lists
    pub learnts: Vec<u32>,
    pub irred: Vec<u32>,
    wasted: usize,
    // heuristics
    act: Vec<f64>,
    pub bumps: Vec<u32>,
    var_inc: f64,
    heap: Vec<u32>,
    hpos: Vec<i32>,
    prev: Vec<u32>,
    next: Vec<u32>,
    btab: Vec<u64>,
    stamp: u64,
    qfirst: u32,
    qlast: u32,
    qunassigned: u32,
    saved: Vec<bool>,
    target: Vec<i8>,
    best: Vec<i8>,
    target_assigned: usize,
    best_assigned: usize,
    // analysis
    seen: Vec<u8>,
    analyzed: Vec<u32>,
    bump_list: Vec<u32>,
    tmp: Vec<Lit>,
    xscratch: Vec<i32>,
    lr_stack: Vec<(u32, u32, u32)>,
    tmp2: Vec<Lit>,
    lvl_stamp: Vec<u64>,
    lvl_counter: u64,
    // search state
    stable_mode: bool,
    ema_fast: Ema,
    ema_slow: Ema,
    conf_since_restart: u64,
    reluctant_u: u64,
    reluctant_v: u64,
    reluctant_limit: u64,
    reduce_count: u64,
    next_reduce: u64,
    next_rephase: u64,
    rephase_count: u64,
    mode_ticks_budget: u64,
    mode_switch_count: u64,
    mode_start_props: u64,
    mode_first_props: u64,
    mode_conflict_limit: u64,
    last_fixed: usize,
    pub elim_stack: Vec<(Lit, Vec<Lit>)>, // (pivot, clause) for model extension
    pub eliminated: Vec<bool>,
    frozen: Vec<bool>,
    next_viv: u64,
    rng: u64,
    pub save_phases: bool,
    pub prof: [u64; 8],
    pub pa: [u64; 4],
    pub pc: [u64; 10],
}

impl Solver {
    pub fn new(nvars: usize, clauses: Vec<Vec<i32>>, xors: Vec<(Vec<i32>, bool)>, use_xor: bool, max_row_len: usize, keep_original: bool) -> Solver {
        let p = Params::from_env();
        let n = nvars;
        let mut s = Solver {
            nvars,
            arena: Vec::with_capacity(clauses.len() * 6 + 4096),
            watchers: Vec::with_capacity(2 * n + 4096),
            wbegin: vec![0; 2 * (n + 1)],
            wend: vec![0; 2 * (n + 1)],
            wcap: vec![0; 2 * (n + 1)],
            wgarbage: 0,
            assigns: vec![0; n + 1],
            trace_vars: {
                std::env::var("XS_TRACE_VARS").ok().and_then(|p| std::fs::read_to_string(p).ok())
                    .map(|s| s.split_whitespace().filter_map(|x| x.parse::<u32>().ok()).collect()).unwrap_or_else(Vec::new)
            },
            trace_out: std::env::var("XS_TRACE_OUT").ok().map(|p| std::io::BufWriter::new(std::fs::File::create(p).expect("XS_TRACE_OUT create"))),
            trace_stride: std::env::var("XS_TRACE_STRIDE").ok().and_then(|s| s.parse().ok()).unwrap_or(256),
            trace_max: std::env::var("XS_TRACE_MAX").ok().and_then(|s| s.parse().ok()).unwrap_or(5000),
            trace_iter: 0,
            trace_samples: 0,
            xor_conf: None,
            msg_var: Vec::new(),
            msg_scale: envf("XS_MSG_SCALE", 1.0),
            msg_last: envb("XS_MSG_LAST", false),
            msg_active: false,
            undec_nonmsg: 0,
            vals: vec![0; 2 * (n + 1)],
            level: vec![0; n + 1],
            reason: vec![NONE; n + 1],
            trail: Vec::with_capacity(n + 1),
            trail_lim: Vec::new(),
            qhead: 0,
            ok: true,
            xor: XorEngine::new(n),
            use_xor,
            stats: Stats { decisions: 0, propagations: 0, conflicts: 0, learnts: 0, restarts: 0, xprops: 0, reduced: 0, max_learnt_len: 0, vivified: 0, viv_strengthened: 0, eliminated: 0, subsumed: 0, rephases: 0, mode_switches: 0 },
            learnts: Vec::new(),
            irred: Vec::new(),
            wasted: 0,
            act: vec![0.0; n + 1],
            bumps: vec![0; n + 1],
            var_inc: 1.0,
            heap: Vec::new(),
            hpos: vec![-1; n + 1],
            prev: vec![0; n + 1],
            next: vec![0; n + 1],
            btab: vec![0; n + 1],
            stamp: 0,
            qfirst: 0,
            qlast: 0,
            qunassigned: 0,
            saved: vec![p.init_phase; n + 1],
            target: vec![0; n + 1],
            best: vec![0; n + 1],
            target_assigned: 0,
            best_assigned: 0,
            seen: vec![0; n + 1],
            analyzed: Vec::new(),
            bump_list: Vec::new(),
            tmp: Vec::new(),
            xscratch: Vec::new(),
            lr_stack: Vec::new(),
            tmp2: Vec::new(),
            lvl_stamp: vec![0; n + 2],
            lvl_counter: 0,
            stable_mode: false,
            ema_fast: Ema::new(p.fast_alpha),
            ema_slow: Ema::new(p.slow_alpha),
            conf_since_restart: 0,
            reluctant_u: 1,
            reluctant_v: 1,
            reluctant_limit: p.reluctant,
            reduce_count: 0,
            next_reduce: p.reduce_int as u64,
            next_rephase: p.rephase_int,
            rephase_count: 0,
            mode_ticks_budget: 0,
            mode_switch_count: 0,
            mode_start_props: 0,
            mode_first_props: 0,
            mode_conflict_limit: p.mode_init,
            last_fixed: 0,
            elim_stack: Vec::new(),
            eliminated: vec![false; n + 1],
            frozen: vec![false; n + 1],
            next_viv: p.viv_int,
            save_phases: true,
            prof: [0; 8],
            pa: [0; 4],
            pc: [0; 10],
            rng: 0x9E3779B97F4A7C15 ^ p.seed.wrapping_mul(0xBF58476D1CE4E5B9),
            keep_short: std::env::var("XS_KEEP_SHORT").ok().and_then(|v| v.parse().ok()).unwrap_or(0),
            p,
            proof: None,
        };
        if use_xor {
            s.xor = XorEngine::build(nvars, &xors, max_row_len, keep_original);
            if s.xor.unsat { s.ok = false; }
            for r in 0..s.xor.n_rows { for &v in s.xor.row(r) { s.frozen[v as usize] = true; } }
        }
        // VMTF queue: var 1 is tried first
        {
            let mut order: Vec<u32> = (1..=n as u32).rev().collect();
            if s.p.seed != 1 {
                for i in (1..order.len()).rev() { let j = (s.rand() % (i as u64 + 1)) as usize; order.swap(i, j); }
                for v in 1..=n { s.act[v] = (s.rand() % 1000) as f64 * 1e-9; }
                if s.p.seed % 2 == 0 { for v in 1..=n { s.saved[v] = s.rand() & 1 == 1; } }
            }
            for v in order { s.vmtf_enqueue(v); }
        }
        // Prior seeding from an activity dump: XS_ACT_SEED=<path> with lines
        // "var bumps activity". Only the activity values are taken, so the
        // search stays a normal VSIDS run, just with a different starting point.
        if let Ok(path) = std::env::var("XS_ACT_SEED") {
            if let Ok(txt) = std::fs::read_to_string(&path) {
                for line in txt.lines() {
                    let mut it = line.split_whitespace();
                    let (a, b) = (it.next(), it.next());
                    if let (Some(a), Some(b)) = (a, b) {
                        if let (Ok(v), Ok(bumps)) = (a.parse::<usize>(), b.parse::<f64>()) {
                            if v >= 1 && v <= n { s.act[v] = bumps; }
                        }
                    }
                }
            }
        }
        // Built-in activity prior: a per-variable bump table measured on a complete
        // run of one instance of this encoding. It only sets the starting VSIDS
        // activity, so the search is a normal run from a different starting point.
        // Gated on the variable count the table was measured at; XS_ACT_PRIOR=0 off.
        if n == crate::prior::PRIOR_NVARS
            && std::env::var("XS_ACT_PRIOR").map(|v| v != "0").unwrap_or(true)
        {
            for &(v, b) in crate::prior::PRIOR.iter() {
                s.act[v as usize] = b as f64;
            }
            if std::env::var("XS_ACT_VERBOSE").is_ok() {
                eprintln!("c activity prior applied: {} vars, {} entries", n, crate::prior::PRIOR.len());
            }
        }
        // Phase prior (experiment): XS_PHASE_PRIOR=<path>, lines "var value" with
        // value 0/1. Sets the starting saved phase for those variables, so early
        // decisions follow it; normal phase saving and rephasing take over after.
        if let Ok(path) = std::env::var("XS_PHASE_PRIOR") {
            if let Ok(txt) = std::fs::read_to_string(&path) {
                let mut cnt = 0usize;
                for line in txt.lines() {
                    let mut it = line.split_whitespace();
                    if let (Some(a), Some(b)) = (it.next(), it.next()) {
                        if let (Ok(v), Ok(val)) = (a.parse::<usize>(), b.parse::<u32>()) {
                            if v >= 1 && v <= n { s.saved[v] = val != 0; cnt += 1; }
                        }
                    }
                }
                if std::env::var("XS_ACT_VERBOSE").is_ok() {
                    eprintln!("c phase prior applied: {} vars", cnt);
                }
            }
        }
        for c in clauses {
            if !s.ok { break; }
            let lits: Vec<Lit> = c.iter().map(|&l| lit_of(l)).collect();
            s.add_clause_initial(lits);
        }
        if use_xor && s.ok {
            let units = s.xor.derived_units.clone();
            for l in units {
                if !s.enqueue(lit_of(l), NONE) { s.ok = false; break; }
            }
            let bins = s.xor.derived_bin.clone();
            for (a, b) in bins {
                s.add_clause_initial(vec![lit_of(a), lit_of(b)]);
                s.add_clause_initial(vec![lit_of(-a), lit_of(-b)]);
            }
        }
        s
    }

    // ------------------------------------------------------------ arena
    #[inline] fn csize(&self, c: usize) -> usize { self.arena[c] as usize }
    #[inline] fn is_learnt(&self, c: usize) -> bool { self.arena[c + 1] & 1 != 0 }
    #[inline] fn is_garbage(&self, c: usize) -> bool { self.arena[c + 1] & 2 != 0 }
    #[inline] fn used(&self, c: usize) -> u32 { (self.arena[c + 1] >> 2) & 3 }
    #[inline] fn set_used(&mut self, c: usize, u: u32) { self.arena[c + 1] = (self.arena[c + 1] & !(3 << 2)) | (u << 2); }
    #[inline] fn lbd(&self, c: usize) -> u32 { self.arena[c + 2] }
    #[inline] fn lits(&self, c: usize) -> &[u32] { &self.arena[c + HDR..c + HDR + self.arena[c] as usize] }

    fn alloc(&mut self, lits: &[Lit], learnt: bool, lbd: u32) -> u32 {
        let c = self.arena.len();
        self.arena.push(lits.len() as u32);
        self.arena.push(if learnt { 1 } else { 0 });
        self.arena.push(lbd);
        self.arena.extend_from_slice(lits);
        c as u32
    }

    fn attach(&mut self, c: u32) {
        let cu = c as usize;
        let (a, b) = (self.arena[cu + HDR], self.arena[cu + HDR + 1]);
        let bin = if self.arena[cu] == 2 { BIN } else { 0 };
        self.wpush(a as usize, Watch { blocker: b, cref: c | bin });
        self.wpush(b as usize, Watch { blocker: a, cref: c | bin });
    }

    /// Append one watch to literal `l`'s list, keeping the list contiguous.
    /// A list grows by moving to the tail with slack, so appends are in place
    /// and a list only moves O(log n) times.
    #[inline]
    fn wpush(&mut self, l: usize, w: Watch) {
        let b = self.wbegin[l] as usize;
        let e = self.wend[l] as usize;
        if e < b + self.wcap[l] as usize {
            self.watchers[e] = w;
            self.wend[l] = (e + 1) as u32;
            return;
        }
        let len = e - b;
        let old_cap = self.wcap[l] as usize;
        let ncap = if len < 4 { 4 } else { 2 * len };
        let nb = self.watchers.len();
        for k in b..e { let x = self.watchers[k]; self.watchers.push(x); }
        self.watchers.push(w);
        for _ in (len + 1)..ncap { self.watchers.push(Watch { blocker: 0, cref: 0 }); }
        self.wbegin[l] = nb as u32;
        self.wend[l] = (nb + len + 1) as u32;
        self.wcap[l] = ncap as u32;
        self.wgarbage += old_cap;
    }

    fn wclear(&mut self) {
        self.watchers.clear();
        for x in self.wbegin.iter_mut() { *x = 0; }
        for x in self.wend.iter_mut() { *x = 0; }
        for x in self.wcap.iter_mut() { *x = 0; }
        self.wgarbage = 0;
    }

    /// Drop dead segments; every list keeps its order and gets some slack.
    fn wcompact(&mut self) {
        let mut out: Vec<Watch> = Vec::with_capacity(self.watchers.len() - self.wgarbage + 64);
        for l in 0..self.wbegin.len() {
            let b = self.wbegin[l] as usize;
            let e = self.wend[l] as usize;
            let len = e - b;
            let ncap = len + len / 2 + 2;
            let nb = out.len();
            out.extend_from_slice(&self.watchers[b..e]);
            for _ in len..ncap { out.push(Watch { blocker: 0, cref: 0 }); }
            self.wbegin[l] = nb as u32;
            self.wend[l] = (nb + len) as u32;
            self.wcap[l] = ncap as u32;
        }
        self.watchers = out;
        self.wgarbage = 0;
    }

    pub fn add_clause_initial(&mut self, mut lits: Vec<Lit>) {
        lits.sort_unstable();
        lits.dedup();
        for w in lits.windows(2) { if w[0] ^ 1 == w[1] { return; } } // tautology
        // drop level-0 false lits, skip if satisfied
        let mut out = Vec::with_capacity(lits.len());
        for &l in &lits {
            let v = self.vals[l as usize];
            if v == 1 { return; }
            if v == -1 { continue; }
            out.push(l);
        }
        if out.is_empty() { self.ok = false; return; }
        if out.len() == 1 {
            if !self.enqueue(out[0], NONE) { self.ok = false; }
            return;
        }
        let c = self.alloc(&out, false, 0);
        self.irred.push(c);
        self.attach(c);
    }

    #[inline] pub fn value(&self, l: i32) -> i8 { self.vals[lit_of(l) as usize] }
    #[inline] pub fn decision_level(&self) -> u32 { self.trail_lim.len() as u32 }

    // ------------------------------------------------------------ VMTF / heap
    fn vmtf_enqueue(&mut self, v: u32) {
        self.prev[v as usize] = self.qlast;
        self.next[v as usize] = 0;
        if self.qlast != 0 { self.next[self.qlast as usize] = v; } else { self.qfirst = v; }
        self.qlast = v;
        self.stamp += 1;
        self.btab[v as usize] = self.stamp;
        self.qunassigned = v;
    }

    fn vmtf_bump(&mut self, v: u32) {
        if self.next[v as usize] == 0 { return; }
        let (pv, nx) = (self.prev[v as usize], self.next[v as usize]);
        if pv != 0 { self.next[pv as usize] = nx; } else { self.qfirst = nx; }
        self.prev[nx as usize] = pv;
        self.vmtf_enqueue_keep(v);
        if self.assigns[v as usize] == 0 { self.qunassigned = v; }
    }
    fn vmtf_enqueue_keep(&mut self, v: u32) {
        self.prev[v as usize] = self.qlast;
        self.next[v as usize] = 0;
        if self.qlast != 0 { self.next[self.qlast as usize] = v; } else { self.qfirst = v; }
        self.qlast = v;
        self.stamp += 1;
        self.btab[v as usize] = self.stamp;
    }

    #[inline] fn heap_lt(&self, a: u32, b: u32) -> bool { self.act[a as usize] > self.act[b as usize] }
    fn heap_up(&mut self, mut i: usize) {
        let x = self.heap[i];
        while i > 0 {
            let par = (i - 1) / 2;
            let px = self.heap[par];
            if self.heap_lt(x, px) { self.heap[i] = px; self.hpos[px as usize] = i as i32; i = par; } else { break; }
        }
        self.heap[i] = x; self.hpos[x as usize] = i as i32;
    }
    fn heap_down(&mut self, mut i: usize) {
        let x = self.heap[i];
        let n = self.heap.len();
        loop {
            let l = 2 * i + 1;
            if l >= n { break; }
            let r = l + 1;
            let c = if r < n && self.heap_lt(self.heap[r], self.heap[l]) { r } else { l };
            let cx = self.heap[c];
            if self.heap_lt(cx, x) { self.heap[i] = cx; self.hpos[cx as usize] = i as i32; i = c; } else { break; }
        }
        self.heap[i] = x; self.hpos[x as usize] = i as i32;
    }
    fn heap_insert(&mut self, v: u32) {
        if self.hpos[v as usize] >= 0 { return; }
        self.heap.push(v);
        let i = self.heap.len() - 1;
        self.hpos[v as usize] = i as i32;
        self.heap_up(i);
    }
    fn heap_pop(&mut self) -> Option<u32> {
        if self.heap.is_empty() { return None; }
        let top = self.heap[0];
        let last = self.heap.pop().unwrap();
        self.hpos[top as usize] = -1;
        if !self.heap.is_empty() {
            self.heap[0] = last; self.hpos[last as usize] = 0;
            self.heap_down(0);
        }
        Some(top)
    }

    fn vsids_bump(&mut self, v: u32) {
        if self.msg_active && self.msg_scale != 1.0 && self.msg_var[v as usize] {
            self.act[v as usize] += self.var_inc * self.msg_scale;
        } else {
            self.act[v as usize] += self.var_inc;
        }
        if self.act[v as usize] > 1e100 {
            for a in self.act.iter_mut() { *a *= 1e-100; }
            self.var_inc *= 1e-100;
        }
        let p = self.hpos[v as usize];
        if p >= 0 { self.heap_up(p as usize); }
    }

    // ------------------------------------------------------------ assignment
    #[inline]
    fn enqueue(&mut self, l: Lit, r: u32) -> bool {
        let cur = self.vals[l as usize];
        if cur != 0 { return cur == 1; }
        let v = var(l);
        self.vals[l as usize] = 1;
        self.vals[(l ^ 1) as usize] = -1;
        self.assigns[v] = if l & 1 == 0 { 1 } else { -1 };
        if self.msg_active && !self.msg_var[v] { self.undec_nonmsg -= 1; }
        self.level[v] = self.trail_lim.len() as u32;
        self.reason[v] = r;
        self.trail.push(l);
        if self.use_xor { let a = self.assigns[v] > 0; tp!(self, 0, self.xor.on_assign(v as u32, a)); }
        true
    }

    fn cancel_until(&mut self, lvl: u32) { tp!(self, 1, self.cancel_until_i(lvl)) }
    fn cancel_until_i(&mut self, lvl: u32) {
        if self.decision_level() <= lvl { return; }
        let lim = self.trail_lim[lvl as usize];
        for i in (lim..self.trail.len()).rev() {
            let l = self.trail[i];
            let v = var(l);
            let xval = self.assigns[v] > 0;
            if self.save_phases { self.saved[v] = l & 1 == 0; }
            self.vals[l as usize] = 0;
            self.vals[(l ^ 1) as usize] = 0;
            self.assigns[v] = 0;
            self.reason[v] = NONE;
            if self.msg_active && !self.msg_var[v] { self.undec_nonmsg += 1; }
            if self.use_xor { tp!(self, 2, self.xor.on_unassign(v as u32, xval)); }
            if self.stable_mode { if self.hpos[v] < 0 { self.heap_insert(v as u32); } }
            else if self.btab[v] > self.btab[self.qunassigned as usize] { self.qunassigned = v as u32; }
        }
        self.trail.truncate(lim);
        self.qhead = self.trail.len();
        self.trail_lim.truncate(lvl as usize);
    }

    #[inline(always)] fn vg(&self, l: Lit) -> i8 { unsafe { *self.vals.get_unchecked(l as usize) } }
    #[inline(always)] fn ag(&self, i: usize) -> u32 { unsafe { *self.arena.get_unchecked(i) } }
    #[inline(always)] fn aset(&mut self, i: usize, v: u32) { unsafe { *self.arena.get_unchecked_mut(i) = v; } }
    // ------------------------------------------------------------ propagation
    fn propagate(&mut self) -> Option<Confl> { tp!(self, 3, self.propagate_i()) }
    fn propagate_i(&mut self) -> Option<Confl> {
        loop {
            let r = tp!(self, 4, self.prop_clauses());
            if r.is_some() { return r; }
            if self.prop_xor_step() {
                if let Some(r) = self.xor_conf.take() { return Some(Confl::Xor(r)); }
                continue;
            }
            return None;
        }
    }
    fn prop_clauses(&mut self) -> Option<Confl> {
            while self.qhead < self.trail.len() {
                let p = self.trail[self.qhead];
                self.qhead += 1;
                self.stats.propagations += 1;
                let fl = p ^ 1;
                let fli = fl as usize;
                let mut i = self.wbegin[fli] as usize;
                let end = self.wend[fli] as usize;
                let mut j = i;
                let mut confl: Option<u32> = None;
                while i < end {
                    let w = self.watchers[i];
                    i += 1;
                    #[cfg(target_arch = "x86_64")]
                    if i < end {
                        let nw = self.watchers[i];
                        if nw.cref & BIN == 0 {
                            unsafe {
                                core::arch::x86_64::_mm_prefetch::<3>(
                                    self.arena.as_ptr().add(nw.cref as usize) as *const i8,
                                );
                            }
                        }
                    }
                    let bv = self.vg(w.blocker);
                    if bv == 1 { self.watchers[j] = w; j += 1; continue; }
                    if w.cref & BIN != 0 {
                        self.watchers[j] = w; j += 1;
                        let c = w.cref & !BIN;
                        if bv == -1 {
                            confl = Some(c);
                            while i < end { self.watchers[j] = self.watchers[i]; i += 1; j += 1; }
                            break;
                        }
                        self.enqueue(w.blocker, c);
                        continue;
                    }
                    let c = w.cref as usize;
                    let base = c + HDR;
                    if self.ag(base) == fl {
                        { let t = self.ag(base + 1); self.aset(base, t); }
                        self.aset(base + 1, fl);
                    }
                    let first = self.ag(base);
                    if first != w.blocker && self.vg(first) == 1 {
                        self.watchers[j] = Watch { blocker: first, cref: w.cref }; j += 1; continue;
                    }
                    let size = self.ag(c) as usize;
                    let mut found = false;
                    for k in 2..size {
                        let lk = self.ag(base + k);
                        if self.vg(lk) != -1 {
                            self.aset(base + 1, lk);
                            self.aset(base + k, fl);
                            self.wpush(lk as usize, Watch { blocker: first, cref: w.cref });
                            found = true;
                            break;
                        }
                    }
                    if found { continue; }
                    self.watchers[j] = Watch { blocker: first, cref: w.cref }; j += 1;
                    if self.vg(first) == -1 {
                        confl = Some(w.cref);
                        while i < end { self.watchers[j] = self.watchers[i]; i += 1; j += 1; }
                        break;
                    } else {
                        self.enqueue(first, w.cref);
                    }
                }
                self.wend[fli] = j as u32;
                if let Some(c) = confl { self.qhead = self.trail.len(); return Some(Confl::Clause(c)); }
            }
            None
    }
    // one XOR queue step; true if a row was processed (loop should continue)
    fn prop_xor_step(&mut self) -> bool { tp!(self, 6, self.prop_xor_step_i()) }
    fn prop_xor_step_i(&mut self) -> bool {
            if self.use_xor {
                let tx: Option<Instant> = None; // wall timers removed: they inflated the measured xor step
                if let Some(r) = self.xor.pop() {
                    let crs = tp!(self, 8, self.xor.check_row(r, &self.assigns));
                    match crs {
                        RowState::Conflict => {
                            if let Some(t) = tx { self.prof[6] += t.elapsed().as_nanos() as u64; }
                            self.qhead = self.trail.len();
                            // signal conflict via sentinel: handled by caller through check below
                            self.xor_conf = Some(r);
                            return true;
                        }
                        RowState::Unit(l) => {
                            let ll = lit_of(l);
                            if self.vals[ll as usize] == 0 {
                                self.stats.xprops += 1;
                                tp!(self, 9, self.enqueue(ll, XREASON | r));
                            }
                        }
                        RowState::Sat => {}
                    }
                    if let Some(t) = tx { self.prof[6] += t.elapsed().as_nanos() as u64; }
                    return true;
                }
                if let Some(t) = tx { self.prof[6] += t.elapsed().as_nanos() as u64; }
            }
            false
    }

    // ------------------------------------------------------------ analysis
    fn fetch_reason(&mut self, v: usize, out: &mut Vec<Lit>) {
        out.clear();
        let r = self.reason[v];
        if r & XREASON != 0 && r != NONE {
            // single pass over the row, solver-lit encoded, no scratch buffer:
            // every other var's literal (false under the assignment), then the
            // propagated literal itself last - byte-identical to the old
            // explain_unit + lit_of pipeline.
            let tx = Instant::now();
            let row = self.xor.row((r & !XREASON) as usize);
            for &x in row {
                let xu = x as usize;
                if xu == v { continue; }
                out.push(((x << 1) | ((self.assigns[xu] > 0) as u32)) as Lit);
            }
            out.push(2 * v as u32 + if self.assigns[v] > 0 { 0 } else { 1 });
            self.prof[7] += tx.elapsed().as_nanos() as u64;
        } else if r != NONE {
            out.extend_from_slice(self.lits(r as usize));
        }
    }

    fn fetch_confl(&mut self, c: Confl, out: &mut Vec<Lit>) {
        out.clear();
        match c {
            Confl::Clause(cr) => out.extend_from_slice(self.lits(cr as usize)),
            Confl::Xor(r) => {
                // single pass: every row literal, false under the assignment.
                let row = self.xor.row(r as usize);
                for &x in row {
                    out.push(((x << 1) | ((self.assigns[x as usize] > 0) as u32)) as Lit);
                }
            }
        }
    }

    fn compute_lbd(&mut self, lits: &[Lit]) -> u32 {
        self.lvl_counter += 1;
        let mut n = 0;
        for &l in lits {
            let lv = self.level[var(l)] as usize;
            if self.lvl_stamp[lv] != self.lvl_counter { self.lvl_stamp[lv] = self.lvl_counter; n += 1; }
        }
        n
    }

    fn lit_redundant(&mut self, l: Lit, abstract_levels: u32) -> bool {
        // iterative DFS in the style of MiniSat's litRedundant; seen: 1 source, 2 removable, 3 failed
        // Every reason is read in place, so no frame owns a buffer that a child
        // frame could clobber: clause reasons come straight from the clause
        // arena (tag = cref) and XOR reasons straight from the XOR row
        // (tag = XREASON|row), each literal rebuilt from the assignment. The
        // one-shared-buffer design that used to be here was the false-UNSAT
        // bug; in-place iteration removes that hazard class completely.
        let mut stack = std::mem::take(&mut self.lr_stack);
        stack.clear();
        stack.push((var(l) as u32, 0, self.reason[var(l)]));
        let ret = 'outer: loop {
            let n = stack.len() - 1;
            let (x, i, tag) = stack[n];
            match self.lr_lit(x, tag, i) {
                Some((q, ni)) => {
                    stack[n].1 = ni;
                    let v = var(q);
                    if v == x as usize || self.level[v] == 0 { continue; }
                    let sv = self.seen[v];
                    if sv == 1 || sv == 2 { continue; }
                    if sv == 3 || self.reason[v] == NONE || (abstract_levels & (1u32 << (self.level[v] & 31))) == 0 {
                        for &(y, _, _) in stack.iter() {
                            if self.seen[y as usize] == 0 { self.seen[y as usize] = 3; self.analyzed.push(y); }
                        }
                        if self.seen[v] == 0 { self.seen[v] = 3; self.analyzed.push(v as u32); }
                        break 'outer false;
                    }
                    stack.push((v as u32, 0, self.reason[v]));
                }
                None => {
                    stack.pop();
                    if self.seen[x as usize] == 0 { self.seen[x as usize] = 2; self.analyzed.push(x); }
                    if stack.is_empty() { break 'outer true; }
                }
            }
        };
        stack.clear();
        self.lr_stack = stack;
        ret
    }

    /// Next reason literal of `x` at position `i`, plus the position to resume
    /// from. `x`'s own literal is skipped: the DFS never expands it.
    #[inline]
    fn lr_lit(&self, x: u32, tag: u32, i: u32) -> Option<(Lit, u32)> {
        if tag == NONE { return None; }
        if tag & XREASON != 0 {
            let row = self.xor.row((tag & !XREASON) as usize);
            let mut k = i as usize;
            while k < row.len() {
                let v = row[k];
                k += 1;
                if v == x { continue; }
                // the literal that is false under the current assignment
                return Some(((v << 1) | ((self.assigns[v as usize] > 0) as u32), k as u32));
            }
            None
        } else {
            let c = tag as usize;
            let k = i as usize;
            if k < self.arena[c] as usize { Some((self.arena[c + HDR + k], (k + 1) as u32)) } else { None }
        }
    }

    /// 1-UIP analysis. Returns (learnt, backtrack level, lbd). learnt[0] is the asserting literal.
    fn analyze(&mut self, confl: Confl) -> (Vec<Lit>, u32, u32) { tp!(self, 5, self.analyze_i(confl)) }
    fn analyze_i(&mut self, confl: Confl) -> (Vec<Lit>, u32, u32) {
        let ta0 = Instant::now();
        let dl = self.decision_level();
        let mut learnt: Vec<Lit> = vec![0];
        self.analyzed.clear();
        self.bump_list.clear();
        let mut path_c: i32 = 0;
        let mut pl: Lit = NONE;
        let mut idx = self.trail.len();
        let mut buf = std::mem::take(&mut self.tmp);
        self.fetch_confl(confl, &mut buf);
        if let Confl::Clause(c) = confl { self.on_clause_used(c as usize); }
        loop {
            for k in 0..buf.len() {
                let q = buf[k];
                let v = var(q);
                if pl != NONE && v == var(pl) { continue; }
                if self.seen[v] == 0 && self.level[v] > 0 {
                    self.seen[v] = 1;
                    self.analyzed.push(v as u32);
                    self.bump_list.push(v as u32);
                    if self.level[v] >= dl { path_c += 1; } else { learnt.push(q); }
                }
            }
            loop {
                idx -= 1;
                if self.seen[var(self.trail[idx])] == 1 { break; }
            }
            pl = self.trail[idx];
            let pv = var(pl);
            self.seen[pv] = 0;
            path_c -= 1;
            if path_c <= 0 { break; }
            let r = self.reason[pv];
            if r != NONE && r & XREASON == 0 { self.on_clause_used(r as usize); }
            self.fetch_reason(pv, &mut buf);
        }
        self.tmp = buf;
        self.pa[0] += ta0.elapsed().as_nanos() as u64;
        let ta0 = Instant::now();
        learnt[0] = pl ^ 1;
        // minimization
        // XS_MIN_MAXLEN=k: skip minimization for learnts longer than k (long
        // learnts come from long XOR reasons; their DFS is the expensive part)
        if self.p.minimize && learnt.len() > 2 && (self.p.min_maxlen == 0 || learnt.len() <= self.p.min_maxlen) {
            let mut abs = 0u32;
            for &l in &learnt[1..] { abs |= 1u32 << (self.level[var(l)] & 31); }
            let mut out = Vec::with_capacity(learnt.len());
            out.push(learnt[0]);
            let skip_xor = self.p.min_xor_skip;
            for i in 1..learnt.len() {
                let l = learnt[i];
                let v = var(l);
                let r = self.reason[v];
                if r == NONE || (skip_xor && r & XREASON != 0) || !self.lit_redundant(l, abs) { out.push(l); }
            }
            learnt = out;
        }
        self.pa[1] += ta0.elapsed().as_nanos() as u64;
        let ta0 = Instant::now();
        // bump
        if self.stable_mode {
            let list = std::mem::take(&mut self.bump_list);
            for &v in &list { self.bumps[v as usize] += 1; self.vsids_bump(v); }
            self.bump_list = list;
        } else {
            let mut list = std::mem::take(&mut self.bump_list);
            if !self.p.bump_nosort { list.sort_unstable_by_key(|&v| self.btab[v as usize]); }
            for &v in &list { self.bumps[v as usize] += 1; self.vmtf_bump(v); }
            self.bump_list = list;
        }
        self.pa[2] += ta0.elapsed().as_nanos() as u64;
        // clear seen
        for k in 0..self.analyzed.len() { let v = self.analyzed[k] as usize; self.seen[v] = 0; }
        self.analyzed.clear();
        // backtrack level
        let mut bt = 0u32;
        if learnt.len() > 1 {
            let mut mi = 1;
            for i in 1..learnt.len() {
                let lv = self.level[var(learnt[i])];
                if lv > self.level[var(learnt[mi])] { mi = i; }
            }
            learnt.swap(1, mi);
            bt = self.level[var(learnt[1])];
        }
        let lbd = self.compute_lbd(&learnt);
        (learnt, bt, lbd)
    }

    fn on_clause_used(&mut self, c: usize) {
        if !self.is_learnt(c) { return; }
        let lbd = self.lbd(c);
        if lbd <= self.p.tier1 { return; }
        // recompute glue
        if lbd > 2 {
            let size = self.csize(c);
            self.lvl_counter += 1;
            let mut n = 0u32;
            for k in 0..size {
                let l = self.arena[c + HDR + k];
                let lv = self.level[var(l)] as usize;
                if self.lvl_stamp[lv] != self.lvl_counter { self.lvl_stamp[lv] = self.lvl_counter; n += 1; }
            }
            if n < lbd { self.arena[c + 2] = n; }
        }
        let nl = self.arena[c + 2];
        self.set_used(c, if nl <= self.tier2() { 2 } else { 1 });
    }

    // ------------------------------------------------------------ clause DB
    fn reduce_db(&mut self) { tp!(self, 7, self.reduce_db_i()) }
    fn reduce_db_i(&mut self) {
        self.stats.reduced += 1;
        if self.wgarbage > self.watchers.len() / 2 && self.watchers.len() > 4096 { self.wcompact(); }
        self.reduce_count += 1;
        // level-0 satisfied clauses
        let fixed = if self.trail_lim.is_empty() { self.trail.len() } else { self.trail_lim[0] };
        let new_fixed = fixed > self.last_fixed;
        self.last_fixed = fixed;
        if new_fixed {
            let all: Vec<u32> = self.irred.iter().chain(self.learnts.iter()).copied().collect();
            for c in all {
                let cu = c as usize;
                if self.is_garbage(cu) { continue; }
                let mut sat = false;
                for &l in self.lits(cu) {
                    if self.vals[l as usize] == 1 && self.level[var(l)] == 0 { sat = true; break; }
                }
                if sat { self.mark_garbage(cu); }
            }
        }
        let mut cand: Vec<(u32, u32, u32)> = Vec::new(); // (cref, lbd, size)
        let lrn = std::mem::take(&mut self.learnts);
        for &c in &lrn {
            let cu = c as usize;
            if self.is_garbage(cu) { continue; }
            let lbd = self.lbd(cu);
            let size = self.csize(cu);
            if size == 2 || lbd <= self.p.tier1 { continue; }
            if self.keep_short > 0 && size <= self.keep_short { continue; }
            let l0 = self.arena[cu + HDR];
            if self.vals[l0 as usize] == 1 && self.reason[var(l0)] == c { continue; }
            let u = self.used(cu);
            if u > 0 { self.set_used(cu, u - 1); if lbd <= self.tier2() || u == 2 { continue; } }
            cand.push((c, lbd, size as u32));
        }
        self.learnts = lrn;
        cand.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(b.2.cmp(&a.2)));
        let k = ((cand.len() as f64) * self.p.reduce_frac) as usize;
        for &(c, _, _) in cand.iter().take(k) { self.mark_garbage(c as usize); }
        self.collect_garbage();
        let inc = self.p.reduce_int * ((self.reduce_count + 1) as f64).sqrt();
        self.next_reduce = self.stats.conflicts + inc as u64;
    }

    #[inline] fn tier2(&self) -> u32 { if self.stable_mode { self.p.tier2s } else { self.p.tier2 } }

    fn mark_garbage(&mut self, c: usize) {
        if self.is_garbage(c) { return; }
        self.proof_del(c);
        self.arena[c + 1] |= 2;
        self.wasted += HDR + self.csize(c);
    }

    fn collect_garbage(&mut self) {
        // compact arena; forward pointers stored in old header word 2
        let old = std::mem::take(&mut self.arena);
        let mut new: Vec<u32> = Vec::with_capacity(old.len() - self.wasted.min(old.len()) + 16);
        let mut map_irred = Vec::with_capacity(self.irred.len());
        let mut map_learnt = Vec::with_capacity(self.learnts.len());
        let mut fwd: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
        let mut oldv = old;
        for (list_i, list) in [&self.irred, &self.learnts].into_iter().enumerate() {
            for &c in list.iter() {
                let cu = c as usize;
                if oldv[cu + 1] & 2 != 0 { continue; }
                let size = oldv[cu] as usize;
                let nc = new.len() as u32;
                new.extend_from_slice(&oldv[cu..cu + HDR + size]);
                fwd.insert(c, nc);
                if list_i == 0 { map_irred.push(nc); } else { map_learnt.push(nc); }
            }
        }
        oldv.clear();
        self.arena = new;
        self.irred = map_irred;
        self.learnts = map_learnt;
        self.wasted = 0;
        // reasons
        for &l in &self.trail {
            let v = var(l);
            let r = self.reason[v];
            if r != NONE && r & XREASON == 0 {
                self.reason[v] = match fwd.get(&r) { Some(&n) => n, None => NONE };
            }
        }
        // rebuild watches
        self.wclear();
        let all: Vec<u32> = self.irred.iter().chain(self.learnts.iter()).copied().collect();
        for c in all { self.attach(c); }
    }

    // ------------------------------------------------------------ decisions & phases
    /// Wire message variables for decision de-prioritization. Inert unless
    /// XS_MSG_SCALE != 1 or XS_MSG_LAST=1.
    pub fn set_msg_vars(&mut self, vars: &[u32]) {
        if self.msg_scale == 1.0 && !self.msg_last { return; }
        self.msg_var = vec![false; self.nvars + 1];
        for &v in vars { if (v as usize) <= self.nvars { self.msg_var[v as usize] = true; } }
        self.undec_nonmsg = (1..=self.nvars).filter(|&v| !self.msg_var[v]).count() as i64;
        self.msg_active = true;
        eprintln!("msg-depri: {} msg vars, scale={}, last={}", vars.len(), self.msg_scale, self.msg_last);
    }

    fn pick_branch(&mut self) -> Option<u32> {
        let freeze = self.msg_active && self.msg_last && self.undec_nonmsg > 0;
        if self.stable_mode {
            if freeze {
                let mut defer: Vec<u32> = Vec::new();
                let mut res = None;
                while let Some(v) = self.heap_pop() {
                    if self.assigns[v as usize] == 0 && !self.eliminated[v as usize] {
                        if !self.msg_var[v as usize] { res = Some(v); break; }
                        defer.push(v);
                    }
                }
                for &v in &defer { self.heap_insert(v); }
                if res.is_some() { return res; }
            }
            while let Some(v) = self.heap_pop() {
                if self.assigns[v as usize] == 0 && !self.eliminated[v as usize] { return Some(v); }
            }
            None
        } else {
            let mut v = self.qunassigned;
            while v != 0 && (self.assigns[v as usize] != 0 || self.eliminated[v as usize]
                || (freeze && self.msg_var[v as usize])) { v = self.prev[v as usize]; }
            if v == 0 { return None; }
            self.qunassigned = v;
            Some(v)
        }
    }

    fn decide_phase(&self, v: usize) -> bool {
        if self.stable_mode && self.target[v] != 0 { return self.target[v] > 0; }
        self.saved[v]
    }

    fn update_target_best(&mut self) {
        // conflict-free prefix: everything before the current (conflicting) level
        let dl = self.trail_lim.len();
        if dl == 0 { return; }
        let upto = self.trail_lim[dl - 1];
        if self.stable_mode && upto > self.target_assigned {
            for i in 0..upto { let l = self.trail[i]; self.target[var(l)] = if l & 1 == 0 { 1 } else { -1 }; }
            self.target_assigned = upto;
        }
        if upto > self.best_assigned {
            for i in 0..upto { let l = self.trail[i]; self.best[var(l)] = if l & 1 == 0 { 1 } else { -1 }; }
            self.best_assigned = upto;
        }
    }

    fn rand(&mut self) -> u64 {
        self.rng ^= self.rng << 13; self.rng ^= self.rng >> 7; self.rng ^= self.rng << 17; self.rng
    }

    fn rephase(&mut self) {
        self.stats.rephases += 1;
        self.rephase_count += 1;
        // sequence: best, original, best, inverted, best, random-flip ... (O I B pattern)
        let kind = match self.rephase_count % 6 { 1 => 'B', 2 => 'O', 3 => 'B', 4 => 'I', 5 => 'B', _ => 'R' };
        for v in 1..=self.nvars {
            match kind {
                'B' => if self.best[v] != 0 { self.saved[v] = self.best[v] > 0; },
                'O' => self.saved[v] = self.p.init_phase,
                'I' => self.saved[v] = !self.p.init_phase,
                _ => { let r = self.rand(); self.saved[v] = r & 1 == 1; }
            }
        }
        for v in 1..=self.nvars { self.target[v] = 0; }
        self.target_assigned = 0;
        if kind != 'B' { self.best_assigned = 0; }
        self.best_assigned = 0;
        self.next_rephase = self.stats.conflicts + self.p.rephase_int * (self.rephase_count + 1);
    }

    fn switch_mode(&mut self) {
        self.stats.mode_switches += 1;
        self.mode_switch_count += 1;
        self.cancel_until(0);
        self.stable_mode = !self.stable_mode;
        if self.stable_mode {
            for v in 1..=self.nvars { if self.assigns[v] == 0 && !self.eliminated[v] { self.heap_insert(v as u32); } }
            self.target_assigned = 0;
            for v in 1..=self.nvars { self.target[v] = 0; }
        } else {
            self.qunassigned = self.qlast;
        }
        self.mode_start_props = self.stats.propagations;
        self.conf_since_restart = 0;
    }

    fn restart_due(&mut self) -> bool {
        if self.stable_mode {
            self.conf_since_restart >= self.reluctant_limit
        } else {
            self.conf_since_restart >= 2 && self.ema_fast.value() > self.p.restart_margin * self.ema_slow.value()
        }
    }

    fn do_restart(&mut self) {
        self.stats.restarts += 1;
        self.conf_since_restart = 0;
        if self.stable_mode {
            let (u, v) = (self.reluctant_u, self.reluctant_v);
            if (u & u.wrapping_neg()) == v { self.reluctant_u = u + 1; self.reluctant_v = 1; } else { self.reluctant_v = v * 2; }
            self.reluctant_limit = self.reluctant_v * self.p.reluctant;
        }
        // trail reuse: keep decisions that would be taken again anyway
        let mut lvl = 0u32;
        if self.p.trail_reuse {
            if let Some(next) = self.peek_next_decision() {
                let key = if self.stable_mode { self.act[next as usize] } else { self.btab[next as usize] as f64 };
                while (lvl as usize) < self.trail_lim.len() {
                    let d = self.trail[self.trail_lim[lvl as usize]];
                    let dv = var(d);
                    let dk = if self.stable_mode { self.act[dv] } else { self.btab[dv] as f64 };
                    if dk > key { lvl += 1; } else { break; }
                }
            }
        }
        self.cancel_until(lvl);
    }

    fn peek_next_decision(&mut self) -> Option<u32> {
        if self.stable_mode {
            while let Some(&v) = self.heap.first() {
                if self.assigns[v as usize] == 0 { return Some(v); }
                self.heap_pop();
            }
            None
        } else {
            let mut v = self.qunassigned;
            while v != 0 && self.assigns[v as usize] != 0 { v = self.prev[v as usize]; }
            if v == 0 { None } else { Some(v) }
        }
    }

    // ------------------------------------------------------------ main loop
    fn extract_model(&self) -> Vec<bool> {
        let mut model = vec![false; self.nvars + 1];
        for v in 1..=self.nvars { model[v] = self.assigns[v] > 0; }
        // model extension for eliminated variables (reverse order)
        let mut vals: Vec<i8> = vec![0; 2 * (self.nvars + 1)];
        for v in 1..=self.nvars {
            if self.eliminated[v] { vals[2 * v] = -1; vals[2 * v + 1] = 1; continue; }
            vals[2 * v] = if model[v] { 1 } else { -1 };
            vals[2 * v + 1] = -vals[2 * v];
        }
        for (pivot, clause) in self.elim_stack.iter().rev() {
            let sat = clause.iter().any(|&l| l != *pivot && vals[l as usize] == 1);
            let pv = var(*pivot);
            if self.eliminated[pv] {
                if !sat {
                    vals[*pivot as usize] = 1; vals[(*pivot ^ 1) as usize] = -1;
                }
            }
        }
        for v in 1..=self.nvars { if self.eliminated[v] { model[v] = vals[2 * v] > 0; } }
        if std::env::var("XS_DEBUG").is_ok() {
            let mut bad = 0;
            for (ei, (pivot, clause)) in self.elim_stack.iter().enumerate() {
                let sat = clause.iter().any(|&l| { let v = var(l); (l & 1 == 0) == model[v] });
                if !sat { bad += 1; eprintln!("DEBUG idx={} elim={:?} clause unsat pivot={} clause={:?}", ei, clause.iter().map(|&l| self.eliminated[var(l)]).collect::<Vec<_>>(), to_i32(*pivot), clause.iter().map(|&l| to_i32(l)).collect::<Vec<_>>()); }
            }
            if bad > 0 { for (ei, (pivot, clause)) in self.elim_stack.iter().enumerate() { eprintln!("STACK {} piv={} cl={:?} model={:?}", ei, to_i32(*pivot), clause.iter().map(|&l| to_i32(l)).collect::<Vec<_>>(), clause.iter().map(|&l| model[var(l)]).collect::<Vec<_>>()); } }
            let mut unass = 0; for v in 1..=self.nvars { if !self.eliminated[v] && self.assigns[v] == 0 { unass += 1; } }
            eprintln!("DEBUG stack={} bad={} unassigned_noneliminated={}", self.elim_stack.len(), bad, unass);
        }
        model
    }

    /// var, bump count, activity - one line each, for post-run analysis.
    /// Reverse unit propagation check: is `lits` implied by the clauses currently
    /// in the solver? Enqueues the negation of every literal at a fresh decision
    /// level and propagates; a conflict means yes. Restores the trail afterwards.
    pub fn rup_check(&mut self, lits: &[Lit]) -> bool {
        if !self.ok { return true; }
        let base = self.decision_level();
        self.trail_lim.push(self.trail.len());
        let mut confl = false;
        for &l in lits {
            if !self.enqueue(l ^ 1, NONE) { confl = true; break; }
        }
        if !confl { confl = self.propagate().is_some(); }
        self.cancel_until(base);
        self.qhead = self.trail.len();
        confl
    }

    /// Propagate the level-0 units already in the clause set.
    pub fn propagate_level0(&mut self) -> bool {
        if !self.ok { return false; }
        if self.propagate().is_some() { self.ok = false; }
        self.ok
    }

    /// Write learnt clauses worth shipping: short and low LBD.
    pub fn dump_lemmas(&self, path: &str, maxlen: usize, maxlbd: u32) {
        use std::io::Write;
        if let Ok(mut f) = std::fs::File::create(path) {
            for &c in self.learnts.iter() {
                let cu = c as usize;
                if self.is_garbage(cu) { continue; }
                if self.csize(cu) > maxlen { continue; }
                if self.lbd(cu) > maxlbd { continue; }
                let mut out = String::new();
                for &l in self.lits(cu) {
                    let v = (l >> 1) as i32;
                    let lit = if l & 1 == 0 { v } else { -v };
                    out.push_str(&format!("{} ", lit));
                }
                writeln!(f, "{}", out.trim_end()).ok();
            }
        }
    }

    // ---------------------------------------------------------------- DRAT
    pub fn open_proof(&mut self, path: &str) {
        if let Ok(f) = std::fs::File::create(path) {
            self.proof = Some(std::io::BufWriter::new(f));
        }
    }

    fn proof_add(&mut self, lits: &[Lit]) {
        if self.proof.is_none() { return; }
        let mut line = String::new();
        for &l in lits {
            let v = (l >> 1) as i32;
            line.push_str(&format!("{} ", if l & 1 == 0 { v } else { -v }));
        }
        line.push_str("0\n");
        use std::io::Write;
        if let Some(p) = self.proof.as_mut() { p.write_all(line.as_bytes()).ok(); }
    }

    fn proof_del(&mut self, c: usize) {
        if self.proof.is_none() { return; }
        let mut line = String::from("d ");
        for &l in self.lits(c) {
            let v = (l >> 1) as i32;
            line.push_str(&format!("{} ", if l & 1 == 0 { v } else { -v }));
        }
        line.push_str("0\n");
        use std::io::Write;
        if let Some(p) = self.proof.as_mut() { p.write_all(line.as_bytes()).ok(); }
    }

    pub fn proof_finish(&mut self, unsat: bool) {
        use std::io::Write;
        if let Some(p) = self.proof.as_mut() {
            if unsat { p.write_all(b"0\n").ok(); }
            p.flush().ok();
        }
    }

    pub fn dump_activity(&self, path: &str) {
        use std::io::Write;
        if let Ok(mut f) = std::fs::File::create(path) {
            for v in 1..=self.nvars {
                writeln!(f, "{} {} {:.6}", v, self.bumps[v], self.act[v]).ok();
            }
        }
    }

    pub fn solve(&mut self, deadline: Option<Instant>) -> Result<Option<Vec<bool>>, ()> {
        if !self.ok { return Ok(None); }
        if self.propagate().is_some() { self.ok = false; return Ok(None); }
        if self.p.bve && !self.use_xor {
            if !self.preprocess_bve(deadline) { return Ok(None); }
        }
        if self.p.bve && self.use_xor { /* variables in XOR rows are frozen; eliminate the rest */
            if !self.preprocess_bve(deadline) { return Ok(None); }
        }
        let t0 = Instant::now();
        #[allow(unused_variables)] let tsc0 = tsc();
        let mut iter: u64 = 0;
        let mut last_report = Instant::now();
        let mut first_phase_done = false;
        self.stable_mode = false;
        self.qunassigned = self.qlast;
        self.mode_start_props = 0;
        loop {
            iter += 1;
            if iter & 1023 == 0 {
                if let Some(d) = deadline { if Instant::now() >= d { return Err(()); } }
                if self.p.verbose && last_report.elapsed().as_secs_f64() >= 10.0 {
                    last_report = Instant::now();
                    #[cfg(feature = "prof")]
                    {
                        let tot = (tsc() - tsc0).max(1) as f64;
                        let f = |i: usize| 100.0 * self.pc[i] as f64 / tot;
                        eprintln!("tsc%: propagate={:.1} [clauses={:.1} xorstep={:.1} (check_row={:.1} xenqueue={:.1})] (xor on_assign={:.1}) cancel_until={:.1} (xor on_unassign={:.1}) analyze={:.1} reduce_db={:.1}", f(3), f(4), f(6), f(8), f(9), f(0), f(1), f(2), f(5), f(7));
                    }
                    eprintln!("prof prop={}ms confl={}ms misc={}ms pick={}ms target={}ms analyze={}ms xprop={}ms xexpl={}ms maxlearnt={} pa={:?}", self.prof[0]/1000000, self.prof[1]/1000000, self.prof[2]/1000000, self.prof[3]/1000000, self.prof[4]/1000000, self.prof[5]/1000000, self.prof[6]/1000000, self.prof[7]/1000000, self.stats.max_learnt_len, self.pa.map(|x| x/1000000));
                    eprintln!("c {:.0}s confl={} dec={} props={} learnts={} irred={} restarts={} mode={} fixed={} arena={}MB",
                        t0.elapsed().as_secs_f64(), self.stats.conflicts, self.stats.decisions, self.stats.propagations,
                        self.learnts.len(), self.irred.len(), self.stats.restarts, if self.stable_mode { "S" } else { "F" },
                        if self.trail_lim.is_empty() { self.trail.len() } else { self.trail_lim[0] }, self.arena.len() * 4 / 1_000_000);
                }
            }
            let tp = Instant::now();
            let pr = self.propagate();
            self.prof[0] += tp.elapsed().as_nanos() as u64;
            if let Some(confl) = pr {
                let ta = Instant::now();
                self.stats.conflicts += 1;
                self.conf_since_restart += 1;
                if self.decision_level() == 0 { self.ok = false; return Ok(None); }
                // xor conflict robustness: conflict level may be lower than current level
                if let Confl::Xor(_) = confl {
                    let mut buf = Vec::new();
                    self.fetch_confl(confl, &mut buf);
                    let mx = buf.iter().map(|&l| self.level[var(l)]).max().unwrap_or(0);
                    if mx == 0 { self.ok = false; return Ok(None); }
                    if mx < self.decision_level() {
                        if std::env::var_os("XS_DEBUG").is_some() {
                            eprintln!("MXLOW mx={} dl={}", mx, self.decision_level());
                        }
                        self.cancel_until(mx);
                    }
                }
                let t1 = Instant::now();
                self.update_target_best();
                self.prof[4] += t1.elapsed().as_nanos() as u64;
                let t1 = Instant::now();
                let (learnt, bt, lbd) = self.analyze(confl);
                self.prof[5] += t1.elapsed().as_nanos() as u64;
                self.stats.max_learnt_len = self.stats.max_learnt_len.max(learnt.len());
                self.ema_fast.update(lbd as f64);
                self.ema_slow.update(lbd as f64);
                self.cancel_until(bt);
                if learnt.len() == 1 {
                    self.proof_add(&learnt);
                    if !self.enqueue(learnt[0], NONE) { self.ok = false; return Ok(None); }
                } else {
                    let c = self.alloc(&learnt, true, if learnt.len() == 2 { 1 } else { lbd });
                    self.learnts.push(c);
                    self.proof_add(&learnt);
                    self.attach(c);
                    self.stats.learnts += 1;
                    self.set_used(c as usize, if lbd <= self.tier2() { 2 } else { 1 });
                    self.enqueue(learnt[0], c);
                }
                if self.stable_mode { self.var_inc /= self.p.vsids_decay; }
                self.prof[1] += ta.elapsed().as_nanos() as u64;
            } else {
                // no conflict: assignment is at a propagation fixpoint; sample it
                if !self.trace_vars.is_empty() && self.trace_out.is_some() && self.trace_samples < self.trace_max {
                    self.trace_iter += 1;
                    if self.trace_iter % self.trace_stride == 0 {
                        use std::io::Write;
                        let f = self.trace_out.as_mut().unwrap();
                        for &v in &self.trace_vars {
                            let ch = match self.assigns[v as usize] { 1 => b'+', -1 => b'-', _ => b'0' };
                            f.write_all(&[ch]).ok();
                        }
                        f.write_all(b"\n").ok();
                        self.trace_samples += 1;
                    }
                }
                let tn = Instant::now();
                if self.stats.conflicts >= self.next_reduce { self.reduce_db(); }
                if self.restart_due() { self.do_restart(); }
                if self.stable_mode && self.stats.conflicts >= self.next_rephase { self.rephase(); }
                if self.p.stable && !self.p.focused_only {
                    let sw = if self.mode_switch_count == 0 {
                        self.stats.conflicts >= self.mode_conflict_limit
                    } else {
                        self.stats.propagations - self.mode_start_props >= self.mode_ticks_budget
                    };
                    if sw {
                        if !first_phase_done {
                            first_phase_done = true;
                            self.mode_first_props = self.stats.propagations.max(1);
                        }
                        self.switch_mode();
                        let k = self.mode_switch_count / 2 + 1;
                        self.mode_ticks_budget = self.mode_first_props * k * k;
                    }
                }
                if self.p.vivify && self.stats.conflicts >= self.next_viv && self.decision_level() == 0 {
                    // inprocessing happens at level 0 right after restart
                    if !self.vivify_round(deadline) { return Ok(None); }
                    self.next_viv = self.stats.conflicts + self.p.viv_int;
                } else if self.p.vivify && self.stats.conflicts >= self.next_viv {
                    self.cancel_until(0);
                    continue;
                }
                self.prof[2] += tn.elapsed().as_nanos() as u64;
                let td = Instant::now();
                let pb = self.pick_branch();
                self.prof[3] += td.elapsed().as_nanos() as u64;
                match pb {
                    None => {
                        if self.trail.len() < self.nvars - self.stats.eliminated as usize {
                            // should not happen: unassigned variable missed
                            for v in 1..=self.nvars {
                                if self.assigns[v] == 0 && !self.eliminated[v] { self.heap_insert(v as u32); self.qunassigned = self.qlast; }
                            }
                            if let Some(v) = self.pick_branch() { self.decide(v); continue; }
                        }
                        return Ok(Some(self.extract_model()));
                    }
                    Some(v) => self.decide(v),
                }
            }
        }
    }

    fn decide(&mut self, v: u32) {
        self.stats.decisions += 1;
        self.trail_lim.push(self.trail.len());
        let ph = self.decide_phase(v as usize);
        let l = 2 * v + if ph { 0 } else { 1 };
        self.enqueue(l, NONE);
    }

    // ------------------------------------------------------------ vivification (level 0, learnt + irredundant short clauses)
    fn vivify_round(&mut self, deadline: Option<Instant>) -> bool {
        crate::inproc::vivify(self, deadline)
    }

    fn preprocess_bve(&mut self, deadline: Option<Instant>) -> bool {
        crate::inproc::bve(self, deadline)
    }
}

// ---- accessors used by inprocessing (crate-visible)
impl Solver {
    pub(crate) fn ip_level0(&self) -> bool { self.trail_lim.is_empty() }
    pub(crate) fn ip_val(&self, l: Lit) -> i8 { self.vals[l as usize] }
    pub(crate) fn ip_lit_level(&self, l: Lit) -> u32 { self.level[var(l)] }
    pub(crate) fn ip_enqueue(&mut self, l: Lit, r: u32) -> bool { self.enqueue(l, r) }
    pub(crate) fn ip_propagate(&mut self) -> Option<Confl> { self.propagate() }
    pub(crate) fn ip_cancel(&mut self, lvl: u32) { self.cancel_until(lvl) }
    pub(crate) fn ip_new_level(&mut self) { self.trail_lim.push(self.trail.len()); }
    pub(crate) fn ip_clause(&self, c: u32) -> Vec<Lit> { self.lits(c as usize).to_vec() }
    pub(crate) fn ip_is_garbage(&self, c: u32) -> bool { self.is_garbage(c as usize) }
    pub(crate) fn ip_is_learnt(&self, c: u32) -> bool { self.is_learnt(c as usize) }
    pub(crate) fn ip_lbd(&self, c: u32) -> u32 { self.lbd(c as usize) }
    pub(crate) fn ip_mark_garbage(&mut self, c: u32) { self.mark_garbage(c as usize) }
    pub(crate) fn ip_reason(&self, v: usize) -> u32 { self.reason[v] }
    pub(crate) fn ip_is_reason(&self, c: u32) -> bool {
        let l0 = self.arena[c as usize + HDR];
        let l1 = self.arena[c as usize + HDR + 1];
        (self.vals[l0 as usize] == 1 && self.reason[var(l0)] == c) || (self.vals[l1 as usize] == 1 && self.reason[var(l1)] == c)
    }
    pub(crate) fn ip_add_clause(&mut self, lits: &[Lit], learnt: bool, lbd: u32) -> u32 {
        // must be called at level 0 with all lits unassigned-or-false; lits[0], lits[1] become watches
        let c = self.alloc(lits, learnt, lbd);
        if learnt { self.learnts.push(c); } else { self.irred.push(c); }
        self.attach(c);
        c
    }
    pub(crate) fn ip_gc_irred_clear(&mut self) { self.irred.clear(); }
    pub(crate) fn ip_gc(&mut self) { self.collect_garbage() }
    pub(crate) fn ip_irred(&self) -> &Vec<u32> { &self.irred }
    pub(crate) fn ip_learnts(&self) -> &Vec<u32> { &self.learnts }
    pub(crate) fn ip_frozen(&self, v: usize) -> bool { self.frozen[v] }
    pub(crate) fn ip_set_eliminated(&mut self, v: usize) { self.eliminated[v] = true; self.stats.eliminated += 1; }
    pub(crate) fn ip_is_eliminated(&self, v: usize) -> bool { self.eliminated[v] }
    pub(crate) fn ip_trail_len(&self) -> usize { self.trail.len() }
    pub(crate) fn ip_set_ok(&mut self, ok: bool) { self.ok = ok; }
    pub(crate) fn ip_clear_watches(&mut self) { self.wclear() }
    pub(crate) fn ip_reattach_all(&mut self) {
        self.wclear();
        let all: Vec<u32> = self.irred.iter().chain(self.learnts.iter()).copied().collect();
        for c in all { if !self.is_garbage(c as usize) { self.attach(c); } }
    }
    pub(crate) fn ip_arena_lits_mut(&mut self, c: u32) -> &mut [u32] {
        let size = self.arena[c as usize] as usize;
        &mut self.arena[c as usize + HDR..c as usize + HDR + size]
    }
    pub(crate) fn ip_shrink_clause(&mut self, c: u32, lits: &[Lit]) {
        // in place shrink (new size <= old); wasted words accounted
        let cu = c as usize;
        let old = self.arena[cu] as usize;
        assert!(lits.len() <= old && lits.len() >= 2);
        for (k, &l) in lits.iter().enumerate() { self.arena[cu + HDR + k] = l; }
        // fill the tail with a dummy so the arena stays walkable if ever scanned; clauses are located via lists
        self.arena[cu] = lits.len() as u32;
        self.wasted += old - lits.len();
        // padding words are unreachable, compaction copies only HDR+size
        let lb = self.arena[cu + 2].min(lits.len() as u32);
        self.arena[cu + 2] = lb;
    }
    pub(crate) fn ip_push_elim(&mut self, pivot: Lit, clause: Vec<Lit>) { self.elim_stack.push((pivot, clause)); }
    pub(crate) fn ip_stats(&mut self) -> &mut Stats { &mut self.stats }
    pub(crate) fn ip_params(&self) -> &Params { &self.p }
    pub(crate) fn ip_nvars(&self) -> usize { self.nvars }
    pub(crate) fn ip_use_xor(&self) -> bool { self.use_xor }
}

impl Solver {
    pub(crate) fn ip_set_save_phases(&mut self, b: bool) { self.save_phases = b; }
    pub(crate) fn ip_vivified(&self, c: u32) -> bool { self.arena[c as usize + 1] & 16 != 0 }
    pub(crate) fn ip_set_vivified(&mut self, c: u32) { self.arena[c as usize + 1] |= 16; }
    pub(crate) fn ip_props(&self) -> u64 { self.stats.propagations }
    pub(crate) fn ip_clause_size(&self, c: u32) -> usize { self.arena[c as usize] as usize }
}

pub fn lit_var(l: Lit) -> usize { var(l) }
