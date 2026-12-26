//! Inprocessing: bounded variable elimination (preprocessing) and vivification.
use crate::cdcl::{Lit, Solver, NONE};
use std::time::Instant;

pub fn vivify(s: &mut Solver, deadline: Option<Instant>) -> bool {
    if !s.ip_level0() { return true; }
    let nv = s.ip_nvars();
    // occurrence counts for literal ordering
    let mut cnt: Vec<u32> = vec![0; 2 * (nv + 1)];
    let all: Vec<u32> = s.ip_irred().iter().chain(s.ip_learnts().iter()).copied().collect();
    for &c in &all {
        if s.ip_is_garbage(c) { continue; }
        for l in s.ip_clause(c) { cnt[l as usize] += 1; }
    }
    // candidates: learnt clauses with small glue not yet vivified, then irredundant ones
    let mut cand: Vec<u32> = Vec::new();
    let tier2 = s.ip_params().tier2s;
    for &c in s.ip_learnts() {
        if s.ip_is_garbage(c) || s.ip_vivified(c) || s.ip_clause_size(c) <= 2 { continue; }
        if s.ip_lbd(c) <= tier2 { cand.push(c); }
    }
    cand.sort_unstable_by_key(|&c| (s.ip_lbd(c), s.ip_clause_size(c)));
    let budget_props = (s.ip_props() / 10).max(200_000);
    let start_props = s.ip_props();
    let mut shrinks: Vec<(u32, Vec<Lit>)> = Vec::new();
    s.ip_set_save_phases(false);
    let mut tried = 0u64;
    for &c in &cand {
        if s.ip_props() - start_props > budget_props { break; }
        if let Some(d) = deadline { if tried & 63 == 0 && Instant::now() >= d { break; } }
        tried += 1;
        s.ip_set_vivified(c);
        let mut lits = s.ip_clause(c);
        // level-0 handling
        if lits.iter().any(|&l| s.ip_val(l) == 1) { s.ip_mark_garbage(c); continue; }
        lits.retain(|&l| s.ip_val(l) != -1);
        lits.sort_unstable_by(|&a, &b| cnt[b as usize].cmp(&cnt[a as usize]).then(a.cmp(&b)));
        let mut decided: Vec<Lit> = Vec::new();
        let mut result: Option<Vec<Lit>> = None;
        let mut kept: Vec<Lit> = Vec::new(); // lits that stay (not implied false)
        for &l in &lits {
            let v = s.ip_val(l);
            if v == -1 {
                // implied false by earlier decisions: drop l (self-subsumption)
                continue;
            }
            if v == 1 {
                let r = s.ip_reason(crate::cdcl::lit_var(l));
                if r == c { kept.push(l); continue; }
                let mut cl = decided.clone();
                cl.push(l);
                result = Some(cl);
                break;
            }
            s.ip_new_level();
            s.ip_enqueue(l ^ 1, NONE);
            decided.push(l);
            kept.push(l);
            if let Some(cf) = s.ip_propagate() {
                // conflict: decided lits suffice, unless the conflict clause is c itself
                let is_self = match cf { crate::cdcl::Confl::Clause(cc) => cc == c, _ => false };
                if !is_self { result = Some(std::mem::take(&mut decided)); }
                break;
            }
        }
        s.ip_cancel(0);
        let orig_len = s.ip_clause_size(c);
        let newc = match result { Some(r) => r, None => kept };
        if newc.len() < orig_len && !newc.is_empty() {
            shrinks.push((c, newc));
        }
    }
    s.ip_set_save_phases(true);
    let mut units: Vec<Lit> = Vec::new();
    let mut nshr = 0u64;
    for (c, newc) in shrinks {
        if newc.len() == 1 { units.push(newc[0]); s.ip_mark_garbage(c); nshr += 1; continue; }
        // new clause must be a subset of the old one with distinct lits
        s.ip_shrink_clause(c, &newc);
        nshr += 1;
    }
    s.ip_stats().vivified += tried;
    s.ip_stats().viv_strengthened += nshr;
    s.ip_reattach_all();
    propagate_units(s, units)
}

struct Store {
    cls: Vec<Vec<Lit>>,
    alive: Vec<bool>,
    occ: Vec<Vec<u32>>,
    elim_flag: Vec<bool>,
}

impl Store {
    fn add(&mut self, r: Vec<Lit>) {
        let id = self.cls.len() as u32;
        for &l in &r { self.occ[l as usize].push(id); }
        self.cls.push(r);
        self.alive.push(true);
    }
}

/// Equivalent literal substitution via SCCs of the binary implication graph.
/// Returns Err(()) on UNSAT, Ok(number of variables substituted).
fn subst(s: &mut Solver, st: &mut Store, n: usize) -> Result<u64, ()> {
    let nl = 2 * (n + 1);
    let mut adj: Vec<Vec<u32>> = vec![Vec::new(); nl];
    for (i, c) in st.cls.iter().enumerate() {
        if st.alive[i] && c.len() == 2 {
            adj[(c[0] ^ 1) as usize].push(c[1]);
            adj[(c[1] ^ 1) as usize].push(c[0]);
        }
    }
    // iterative Tarjan
    let mut index: Vec<u32> = vec![NONE; nl];
    let mut low: Vec<u32> = vec![0; nl];
    let mut onstack = vec![false; nl];
    let mut comp: Vec<u32> = vec![NONE; nl];
    let mut stack: Vec<u32> = Vec::new();
    let mut idx = 0u32;
    let mut ncomp = 0u32;
    let mut members: Vec<Vec<u32>> = Vec::new();
    for root in 2..nl as u32 {
        if index[root as usize] != NONE { continue; }
        let mut call: Vec<(u32, usize)> = vec![(root, 0)];
        index[root as usize] = idx; low[root as usize] = idx; idx += 1;
        stack.push(root); onstack[root as usize] = true;
        while let Some(&(v, ei)) = call.last() {
            if ei < adj[v as usize].len() {
                let w = adj[v as usize][ei];
                call.last_mut().unwrap().1 += 1;
                if index[w as usize] == NONE {
                    index[w as usize] = idx; low[w as usize] = idx; idx += 1;
                    stack.push(w); onstack[w as usize] = true;
                    call.push((w, 0));
                } else if onstack[w as usize] {
                    low[v as usize] = low[v as usize].min(index[w as usize]);
                }
            } else {
                if low[v as usize] == index[v as usize] {
                    let mut m = Vec::new();
                    loop {
                        let w = stack.pop().unwrap();
                        onstack[w as usize] = false;
                        comp[w as usize] = ncomp;
                        m.push(w);
                        if w == v { break; }
                    }
                    members.push(m);
                    ncomp += 1;
                }
                call.pop();
                if let Some(&(p, _)) = call.last() { low[p as usize] = low[p as usize].min(low[v as usize]); }
            }
        }
    }
    for v in 1..=n {
        if comp[2 * v] != NONE && comp[2 * v] == comp[2 * v + 1] { return Err(()); }
    }
    let mut map: Vec<u32> = (0..nl as u32).collect();
    let mut done = vec![false; ncomp as usize];
    for c in 0..ncomp as usize {
        if done[c] || members[c].len() < 2 { continue; }
        // representative: frozen preferred, else min var
        let mut rep = members[c][0];
        for &l in &members[c] {
            let (lv, rv) = (crate::cdcl::lit_var(l), crate::cdcl::lit_var(rep));
            let lf = s.ip_frozen(lv); let rf = s.ip_frozen(rv);
            if (lf && !rf) || (lf == rf && lv < rv) { rep = l; }
        }
        let mirror_c = comp[(members[c][0] ^ 1) as usize] as usize;
        done[c] = true; done[mirror_c] = true;
        for &l in &members[c] {
            let lv = crate::cdcl::lit_var(l);
            if l != rep && !s.ip_frozen(lv) { map[l as usize] = rep; map[(l ^ 1) as usize] = rep ^ 1; }
        }
    }
    let mut count = 0u64;
    let mut changed_any = false;
    for v in 1..=n {
        if map[2 * v] != (2 * v) as u32 && !st.elim_flag[v] {
            let r = map[2 * v];
            let x = (2 * v) as u32;
            // x == r : (x | ~r) pivot x ; (~x | r) pivot ~x
            s.ip_push_elim(x ^ 1, vec![x ^ 1, r]);
            s.ip_push_elim(x, vec![x, r ^ 1]);
            st.elim_flag[v] = true;
            s.ip_set_eliminated(v);
            count += 1; changed_any = true;
        }
    }
    if !changed_any { return Ok(0); }
    let old_len = st.cls.len();
    for i in 0..old_len {
        if !st.alive[i] { continue; }
        if !st.cls[i].iter().any(|&l| map[l as usize] != l) { continue; }
        st.alive[i] = false;
        let mut r: Vec<Lit> = st.cls[i].iter().map(|&l| map[l as usize]).collect();
        r.sort_unstable(); r.dedup();
        if r.windows(2).any(|w| w[0] & !1 == w[1] & !1) { continue; }
        st.add(r);
    }
    for o in st.occ.iter_mut() { o.retain(|&c| (c as usize) >= old_len || true); }
    Ok(count)
}


/// Congruence closure (gate-based equivalence detection): finds AND2, XOR3 and XOR4 gates
/// in the irredundant clauses and adds binary equivalences for gates with equal inputs.
fn congruence(st: &mut Store) -> u64 {
    use std::collections::{HashMap, HashSet};
    let mut bins: HashSet<(u32, u32)> = HashSet::new();
    let mut tern: Vec<[u32; 3]> = Vec::new();
    let mut xm: HashMap<Vec<u32>, u16> = HashMap::new();
    for (i, c) in st.cls.iter().enumerate() {
        if !st.alive[i] { continue; }
        match c.len() {
            2 => { bins.insert((c[0], c[1])); }
            3 | 4 => {
                if c.len() == 3 { tern.push([c[0], c[1], c[2]]); }
                let vars: Vec<u32> = c.iter().map(|&l| l >> 1).collect();
                if vars.windows(2).any(|w| w[0] >= w[1]) { continue; }
                let mut pat = 0usize;
                for (j, &l) in c.iter().enumerate() { pat |= ((l & 1) as usize) << j; }
                *xm.entry(vars).or_insert(0) |= 1u16 << pat;
            }
            _ => {}
        }
    }
    let mut eqs: Vec<(u32, u32)> = Vec::new(); // literal pairs known equal
    // XOR gates
    let mut idx: HashMap<Vec<u32>, (u32, u32)> = HashMap::new(); // sub-key -> (dropped var, parity)
    for (vars, mask) in xm.iter() {
        let k = vars.len();
        for q in 0..2u32 {
            let mut full = true;
            for pat in 0..(1usize << k) {
                if (pat.count_ones() & 1) == q && (mask >> pat) & 1 == 0 { full = false; break; }
            }
            if !full { continue; }
            let p = q ^ 1;
            for d in 0..k {
                let dv = vars[d];
                let mut key: Vec<u32> = Vec::with_capacity(k.saturating_sub(1));
                key.extend_from_slice(&vars[..d]);
                key.extend_from_slice(&vars[d + 1..]);
                if let Some(&(ov, op)) = idx.get(&key) {
                    if ov != dv {
                        let neg = (p ^ op) & 1;
                        eqs.push((2 * dv, 2 * ov + neg));
                    }
                } else {
                    idx.insert(key, (dv, p));
                }
            }
        }
    }
    // AND2 gates: o = x & y  <=> (~o|x) (~o|y) (o|~x|~y)
    let mut am: HashMap<(u32, u32), u32> = HashMap::new();
    for t in &tern {
        for i in 0..3 {
            let o = t[i];
            let (a, b) = match i { 0 => (t[1], t[2]), 1 => (t[0], t[2]), _ => (t[0], t[1]) };
            // inputs are ~a and ~b; need binaries (~o | ~a) and (~o | ~b)
            let b1 = { let (x, y) = (o ^ 1, a ^ 1); if x < y { (x, y) } else { (y, x) } };
            let b2 = { let (x, y) = (o ^ 1, b ^ 1); if x < y { (x, y) } else { (y, x) } };
            if bins.contains(&b1) && bins.contains(&b2) {
                let (ia, ib) = (a ^ 1, b ^ 1);
                let key = if ia < ib { (ia, ib) } else { (ib, ia) };
                if let Some(&o2) = am.get(&key) {
                    if o2 != o && o2 != (o ^ 1) { eqs.push((o, o2)); }
                } else { am.insert(key, o); }
            }
        }
    }
    let mut added = 0u64;
    for (x, y) in eqs {
        if x == y { continue; }
        let b1 = if x < (y ^ 1) { (x, y ^ 1) } else { (y ^ 1, x) };
        let b2 = if (x ^ 1) < y { (x ^ 1, y) } else { (y, x ^ 1) };
        if b1.0 >> 1 == b1.1 >> 1 { continue; }
        let mut new = false;
        if bins.insert(b1) { st.add(vec![b1.0, b1.1]); new = true; }
        if bins.insert(b2) { st.add(vec![b2.0, b2.1]); new = true; }
        if new { added += 1; }
    }
    added
}


/// Find a gate definition for variable v among its clauses. Returns clause ids of the gate (empty: none).
fn find_gate(st: &Store, pl: u32, nl: u32, pos: &[u32], neg: &[u32]) -> Vec<u32> {
    // AND gate in either polarity: clause (x | ~a1 .. ~ak) plus binaries (~x | ai)
    for &(from, to, xl, nxl) in &[(pos, neg, pl, nl), (neg, pos, nl, pl)] {
        for &c in from {
            let cl = &st.cls[c as usize];
            if cl.len() < 3 || cl.len() > 6 { continue; }
            let mut g = vec![c];
            let mut all = true;
            for &l in cl.iter() {
                if l == xl { continue; }
                let want = { let (a, b) = (nxl, l ^ 1); if a < b { [a, b] } else { [b, a] } };
                match to.iter().find(|&&d| st.cls[d as usize].len() == 2 && st.cls[d as usize][..] == want) {
                    Some(&d) => g.push(d),
                    None => { all = false; break; }
                }
            }
            if all { return g; }
        }
    }
    // XOR gate over 3 or 4 variables
    for &c in pos.iter().chain(neg.iter()) {
        let cl = &st.cls[c as usize];
        let k = cl.len();
        if !(3..=4).contains(&k) { continue; }
        let vars: Vec<u32> = cl.iter().map(|&l| l >> 1).collect();
        let q = cl.iter().fold(0u32, |a, &l| a ^ (l & 1));
        let mut g: Vec<u32> = Vec::new();
        for &d in pos.iter().chain(neg.iter()) {
            let dl = &st.cls[d as usize];
            if dl.len() != k { continue; }
            if dl.iter().zip(vars.iter()).any(|(&l, &v)| l >> 1 != v) { continue; }
            if dl.iter().fold(0u32, |a, &l| a ^ (l & 1)) != q { continue; }
            g.push(d);
        }
        let mut pats: Vec<usize> = g.iter().map(|&d| st.cls[d as usize].iter().enumerate().fold(0usize, |a, (j, &l)| a | (((l & 1) as usize) << j))).collect();
        pats.sort_unstable(); pats.dedup();
        if pats.len() == (1usize << (k - 1)) { return g; }
    }
    Vec::new()
}

fn bve_pass(s: &mut Solver, st: &mut Store, n: usize, deadline: Option<Instant>, bound: usize) -> Result<u64, ()> {
    let maxocc = std::env::var("XS_OCCLIM").ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(2000);
    let clause_lim = s.ip_params().bve_clause_lim;
    let use_gate = std::env::var("XS_GATE").map(|v| v != "0").unwrap_or(true);
    let mut order: Vec<(u64, u32)> = Vec::new();
    for v in 1..=n {
        if st.elim_flag[v] || s.ip_frozen(v) || s.ip_val((2 * v) as u32) != 0 { continue; }
        let p = st.occ[2 * v].iter().filter(|&&c| st.alive[c as usize]).count() as u64;
        let q = st.occ[2 * v + 1].iter().filter(|&&c| st.alive[c as usize]).count() as u64;
        if (p + q) as usize > maxocc && p != 0 && q != 0 { continue; }
        order.push((p * q, v as u32));
    }
    order.sort_unstable();
    let mut done = 0u64;
    for &(_, v) in &order {
        let v = v as usize;
        if st.elim_flag[v] { continue; }
        if let Some(d) = deadline { if Instant::now() >= d { break; } }
        let pl = (2 * v) as u32;
        let nl = pl + 1;
        let pos: Vec<u32> = st.occ[pl as usize].iter().copied().filter(|&c| st.alive[c as usize]).collect();
        let neg: Vec<u32> = st.occ[nl as usize].iter().copied().filter(|&c| st.alive[c as usize]).collect();
        st.occ[pl as usize] = pos.clone();
        st.occ[nl as usize] = neg.clone();
        let limit = pos.len() + neg.len() + bound;
        if (pos.len() + neg.len() > maxocc) && !pos.is_empty() && !neg.is_empty() { continue; }
        let mut resolvents: Vec<Vec<Lit>> = Vec::new();
        let mut ok = true;
        let gate: Vec<u32> = if use_gate { find_gate(st, pl, nl, &pos, &neg) } else { Vec::new() };
        'outer: for &p in &pos {
            for &q in &neg {
                if !gate.is_empty() && gate.contains(&p) == gate.contains(&q) { continue; }
                let (a, b) = (&st.cls[p as usize], &st.cls[q as usize]);
                let mut r: Vec<Lit> = Vec::with_capacity(a.len() + b.len());
                let (mut i, mut j) = (0, 0);
                while i < a.len() || j < b.len() {
                    let x = if i < a.len() && (j >= b.len() || a[i] <= b[j]) { let t = a[i]; i += 1; if j < b.len() && b[j] == t { j += 1; } t } else { let t = b[j]; j += 1; t };
                    if x == pl || x == nl { continue; }
                    r.push(x);
                }
                if r.windows(2).any(|w| w[0] & !1 == w[1] & !1 && w[0] != w[1]) { continue; }
                if r.len() > clause_lim { ok = false; break 'outer; }
                resolvents.push(r);
                if resolvents.len() > limit { ok = false; break 'outer; }
            }
        }
        if !ok { continue; }
        // gate clauses are pushed first so reconstruction (reverse order) applies them last
        for pass in 0..2 {
            for &p in &pos { if gate.contains(&p) == (pass == 0) { s.ip_push_elim(pl, st.cls[p as usize].clone()); } }
            for &q in &neg { if gate.contains(&q) == (pass == 0) { s.ip_push_elim(nl, st.cls[q as usize].clone()); } }
        }
        for &p in &pos { st.alive[p as usize] = false; }
        for &q in &neg { st.alive[q as usize] = false; }
        for r in resolvents {
            if r.is_empty() { return Err(()); }
            st.add(r);
        }
        st.elim_flag[v] = true;
        s.ip_set_eliminated(v);
        done += 1;
    }
    Ok(done)
}

pub fn bve(s: &mut Solver, deadline: Option<Instant>) -> bool {
    if !s.ip_level0() { return true; }
    let n = s.ip_nvars();
    let verbose = s.ip_params().verbose;
    let do_subst = s.ip_params().subst;
    let t0 = Instant::now();
    let mut st = Store { cls: Vec::new(), alive: Vec::new(), occ: vec![Vec::new(); 2 * (n + 1)], elim_flag: vec![false; n + 1] };
    let old: Vec<u32> = s.ip_irred().clone();
    for &c in &old {
        if s.ip_is_garbage(c) { continue; }
        let mut lits = s.ip_clause(c);
        if lits.iter().any(|&l| s.ip_val(l) == 1) { continue; }
        lits.retain(|&l| s.ip_val(l) == 0);
        if lits.is_empty() { s.ip_set_ok(false); return false; }
        lits.sort_unstable(); lits.dedup();
        if lits.windows(2).any(|w| w[0] >> 1 == w[1] >> 1) { continue; }
        st.add(lits);
    }
    let nclauses0 = st.alive.len();
    let mut elim_total = 0u64;
    let mut subst_total = 0u64;
    let maxb: usize = std::env::var("XS_BVE_BOUND").ok().and_then(|v| v.parse().ok()).unwrap_or(16);
    let mut bound = 0usize;
    for round in 0..40 {
        let mut ns = 0;
        if do_subst {
            ns = match subst(s, &mut st, n) { Ok(c) => c, Err(()) => { s.ip_set_ok(false); return false; } };
            subst_total += ns;
        }
        let mut ncc = 0;
        if std::env::var("XS_CC").map(|v| v != "0").unwrap_or(true) && do_subst {
            ncc = congruence(&mut st);
            if ncc > 0 {
                ns += match subst(s, &mut st, n) { Ok(c) => c, Err(()) => { s.ip_set_ok(false); return false; } };
            }
        }
        let ne = match bve_pass(s, &mut st, n, deadline, bound) { Ok(c) => c, Err(()) => { s.ip_set_ok(false); return false; } };
        elim_total += ne;
        if verbose { eprintln!("c bve round {} substituted {} cc {} eliminated {} t={:.2}s", round, ns, ncc, ne, t0.elapsed().as_secs_f64()); }
        if ns == 0 && ne == 0 {
            if bound >= maxb { break; }
            bound = if bound == 0 { 1 } else { (bound * 2).min(maxb) };
        }
        if let Some(d) = deadline { if Instant::now() >= d { break; } }
    }
    for &c in &old { s.ip_mark_garbage(c); }
    s.ip_gc_irred_clear();
    let mut units: Vec<Lit> = Vec::new();
    let mut nnew = 0usize;
    for (i, c) in st.cls.iter().enumerate() {
        if !st.alive[i] { continue; }
        if c.len() == 1 { units.push(c[0]); continue; }
        s.ip_add_clause(c, false, 0);
        nnew += 1;
    }
    s.ip_gc();
    if !propagate_units(s, units) { return false; }
    if verbose { eprintln!("c bve done: clauses {} -> {} eliminated {} substituted {} t={:.2}s", nclauses0, nnew, elim_total, subst_total, t0.elapsed().as_secs_f64()); }
    true
}

/// Enqueue the units an inprocessing pass produced, then propagate them.
///
/// A conflict on either step means the formula is already decided: the solver
/// is marked not-ok and the caller stops. Both passes wrote these five lines
/// out; one of them forgetting the `ip_set_ok(false)` would leave the solver
/// carrying on with a formula it knows is contradictory.
fn propagate_units(s: &mut Solver, units: Vec<Lit>) -> bool {
    for u in units {
        if !s.ip_enqueue(u, NONE) {
            s.ip_set_ok(false);
            return false;
        }
    }
    if s.ip_propagate().is_some() {
        s.ip_set_ok(false);
        return false;
    }
    true
}
