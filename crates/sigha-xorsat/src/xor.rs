//! Native XOR constraints with Gauss-Jordan elimination.
//!
//! Every XOR constraint is an equation over GF(2). At startup the whole system
//! is put into row-echelon form (incremental Gauss-Jordan: each new row is
//! reduced against the existing pivots, then its own pivot is registered). The
//! reduced rows are equivalent to the input system, so propagating on them is
//! sound, and an explanation for any propagation is a consequence of the
//! original XOR constraints.
//!
//! During search the engine only maintains, per row, the number of unassigned
//! variables and a queue of rows that became unit or fully assigned. Rows are
//! stored sparsely (sorted variable lists), with an occurrence list per
//! variable so an assignment only touches the rows that contain it.

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum RowState { Sat, Unit(i32), Conflict }

pub struct XorEngine {
    // Flat storage: row r is row_data[row_off[r]..row_off[r+1]], the occurrence
    // list of var v is occ_data[occ_off[v]..occ_off[v+1]]. Both are built once
    // and never change, so every access is one contiguous read.
    pub row_off: Vec<u32>,
    pub row_data: Vec<u32>,
    pub rhs: Vec<bool>,
    pub occ_off: Vec<u32>,
    pub occ_data: Vec<u32>,
    pub cnt: Vec<u32>,
    par: Vec<bool>,
    queue: Vec<u32>,
    inq: Vec<bool>,
    // Packed per-row state (flag XS_XPACK=1): cnt<<2 | par<<1 | inq, one cache line per touch.
    st: Vec<u32>,
    packed: bool,
    pub unsat: bool,
    pub n_input: usize,
    pub n_rows: usize,
    pub n_units: usize,
    pub n_bin: usize,
    pub sum_len: usize,
    pub max_len: usize,
    pub derived_units: Vec<i32>,
    pub derived_bin: Vec<(i32, i32)>,
    pub conflict: Option<u32>,
    pub prop_count: u64,
}

fn normalize(lits: &[i32], rhs: bool) -> (Vec<u32>, bool) {
    let mut v: Vec<u32> = lits.iter().map(|l| l.unsigned_abs()).collect();
    let mut r = rhs;
    for &l in lits { if l < 0 { r = !r; } }
    v.sort_unstable();
    let mut out = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        let mut j = i + 1;
        while j < v.len() && v[j] == v[i] { j += 1; }
        if (j - i) % 2 == 1 { out.push(v[i]); }
        i = j;
    }
    (out, r)
}

fn sym_diff(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        if i < a.len() && (j == b.len() || a[i] < b[j]) { out.push(a[i]); i += 1; }
        else if j < b.len() && (i == a.len() || b[j] < a[i]) { out.push(b[j]); j += 1; }
        else { i += 1; j += 1; }
    }
    out
}

impl XorEngine {
    #[inline]
    pub fn row(&self, r: usize) -> &[u32] {
        &self.row_data[self.row_off[r] as usize..self.row_off[r + 1] as usize]
    }

    pub fn new(nvars: usize) -> XorEngine {
        XorEngine {
            row_off: vec![0], row_data: Vec::new(), rhs: Vec::new(),
            occ_off: vec![0; nvars + 2], occ_data: Vec::new(),
            cnt: Vec::new(), par: Vec::new(), queue: Vec::new(), inq: Vec::new(), st: Vec::new(), packed: false, unsat: false,
            n_input: 0, n_rows: 0, n_units: 0, n_bin: 0, sum_len: 0, max_len: 0,
            derived_units: Vec::new(), derived_bin: Vec::new(), conflict: None, prop_count: 0,
        }
    }

    /// Gauss-Jordan over the whole XOR system. `max_len` caps how long a row
    /// may grow before we stop using it as a reduction target (it stays in the
    /// system, so nothing is lost; it just stops eliminating other rows).
    pub fn build(nvars: usize, xors: &[(Vec<i32>, bool)], max_len: usize, keep_original: bool) -> XorEngine {
        let _ = max_len; // kept for callers/API; long rows are never dropped any more
        let mut e = XorEngine::new(nvars);
        e.n_input = xors.len();
        let mut originals: Vec<(Vec<u32>, bool)> = Vec::new();
        for (lits, rhs) in xors {
            let (v, r) = normalize(lits, *rhs);
            if v.is_empty() { if r { e.unsat = true; } continue; }
            originals.push((v, r));
        }
        let mut pivot: Vec<i32> = vec![-1; nvars + 1];
        let mut reduced_rows: Vec<(Vec<u32>, bool)> = Vec::new();
        for (lits, rhs) in xors {
            let (mut vars, mut r) = normalize(lits, *rhs);
            if vars.is_empty() {
                if r { e.unsat = true; }
                continue;
            }
            // reduce against existing pivots
            let mut changed = true;
            while changed {
                changed = false;
                for i in 0..vars.len() {
                    let v = vars[i];
                    let p = pivot[v as usize];
                    if p >= 0 {
                        let prow = &reduced_rows[p as usize].0;
                        let prhs = reduced_rows[p as usize].1;
                        vars = sym_diff(&vars, prow);
                        r ^= prhs;
                        changed = true;
                        break;
                    }
                }
            }
            if vars.is_empty() {
                if r { e.unsat = true; }
                continue;
            }
            let pv = vars[0] as usize;
            pivot[pv] = reduced_rows.len() as i32;
            reduced_rows.push((vars, r));
        }
        // materialize: original (local) rows first when requested, then the
        // Gauss-Jordan rows. Both sets are consequences of the input system.
        let mut all_rows: Vec<(Vec<u32>, bool)> = Vec::new();
        {
            let mut seen: std::collections::HashSet<(Vec<u32>, bool)> = std::collections::HashSet::new();
            if keep_original {
                for (v, r) in originals {
                    if seen.insert((v.clone(), r)) { all_rows.push((v, r)); }
                }
            }
            // Every reduced row is a consequence of the input system, so all of them
            // must stay in the engine: max_len only decides which rows are used as
            // elimination targets (see the pivot registration above). Dropping long
            // rows here silently weakened the formula (the --no-orig-rows path could
            // then answer SAT with a model that violates an input XOR).
            // Optional cap: drop derived rows longer than XS_XOR_MAXROW. Sound only
            // because every original row is kept, so the constraint set is unchanged;
            // it only gives up propagation strength from long combined rows (whose
            // explanations are also the long reasons that bloat learnt clauses).
            let maxrow: usize = std::env::var("XS_XOR_MAXROW").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
            for (v, r) in reduced_rows {
                if maxrow > 0 && keep_original && v.len() > maxrow { continue; }
                if seen.insert((v.clone(), r)) { all_rows.push((v, r)); }
            }
        }
        let reduced_rows = all_rows;
        let mut nrows = 0u32;
        e.row_off.clear();
        e.row_off.push(0);
        for (vars, r) in reduced_rows {
            e.row_data.extend_from_slice(&vars);
            e.row_off.push(e.row_data.len() as u32);
            e.rhs.push(r);
            e.cnt.push(0);
            nrows += 1;
        }
        e.n_rows = nrows as usize;
        // flat occurrence lists: counting sort over vars
        {
            let nv = nvars + 1;
            let mut off = vec![0u32; nv + 1];
            for &v in &e.row_data { off[v as usize + 1] += 1; }
            for i in 1..=nv { off[i] += off[i - 1]; }
            let mut data = vec![0u32; e.row_data.len()];
            let mut fill = off.clone();
            for i in 0..e.n_rows {
                for &v in e.row(i) {
                    let p = fill[v as usize] as usize;
                    data[p] = i as u32;
                    fill[v as usize] += 1;
                }
            }
            e.occ_off = off;
            e.occ_data = data;
        }
        for i in 0..e.n_rows {
            let (len, r0, r1) = { let row = e.row(i); (row.len(), row[0] as i32, if row.len() > 1 { row[1] as i32 } else { 0 }) };
            e.sum_len += len;
            if len > e.max_len { e.max_len = len; }
            if len == 1 {
                e.n_units += 1;
                e.derived_units.push(if e.rhs[i] { r0 } else { -r0 });
            } else if len == 2 {
                e.n_bin += 1;
                if e.rhs[i] { e.derived_bin.push((r0, r1)); } else { e.derived_bin.push((r0, -r1)); }
            }
        }
        e.inq = vec![false; e.n_rows];
        // initial counts: everything unassigned
        for i in 0..e.n_rows {
            e.cnt[i] = e.row(i).len() as u32;
            if e.cnt[i] <= 1 { e.queue.push(i as u32); e.inq[i] = true; }
        }
        e.par = vec![false; e.n_rows];
        e.packed = std::env::var("XS_XPACK").map(|v| v == "1").unwrap_or(false);
        if e.packed {
            e.st = (0..e.n_rows).map(|i| (e.cnt[i] << 2) | if e.inq[i] { 1 } else { 0 }).collect();
        }
        e
    }

    #[inline]
    pub fn on_assign(&mut self, v: u32, val: bool) {
        let lo = self.occ_off[v as usize] as usize;
        let hi = self.occ_off[v as usize + 1] as usize;
        if self.packed {
            let flip = if val { 2u32 } else { 0 };
            for k in lo..hi {
                let r = unsafe { *self.occ_data.get_unchecked(k) } as usize;
                let x = unsafe { self.st.get_unchecked_mut(r) };
                *x = x.wrapping_sub(4) ^ flip;
                if (*x >> 2) <= 1 && *x & 1 == 0 {
                    *x |= 1;
                    self.queue.push(r as u32);
                }
            }
            return;
        }
        for k in lo..hi {
            let r = self.occ_data[k] as usize;
            self.cnt[r] -= 1;
            if val { self.par[r] = !self.par[r]; }
            if self.cnt[r] <= 1 && !self.inq[r] {
                self.inq[r] = true;
                self.queue.push(r as u32);
            }
        }
    }

    #[inline]
    pub fn on_unassign(&mut self, v: u32, val: bool) {
        let lo = self.occ_off[v as usize] as usize;
        let hi = self.occ_off[v as usize + 1] as usize;
        if self.packed {
            let flip = if val { 2u32 } else { 0 };
            for k in lo..hi {
                let r = unsafe { *self.occ_data.get_unchecked(k) } as usize;
                let x = unsafe { self.st.get_unchecked_mut(r) };
                *x = x.wrapping_add(4) ^ flip;
            }
            return;
        }
        for k in lo..hi {
            let r = self.occ_data[k] as usize;
            self.cnt[r] += 1;
            if val { self.par[r] = !self.par[r]; }
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<u32> {
        if let Some(r) = self.queue.pop() {
            if self.packed { self.st[r as usize] &= !1; } else { self.inq[r as usize] = false; }
            return Some(r);
        }
        None
    }

    pub fn check_row(&self, r: u32, assigns: &[i8]) -> RowState {
        let ri = r as usize;
        let (c, pr) = if self.packed { let x = self.st[ri]; (x >> 2, x & 2 != 0) } else { (self.cnt[ri], self.par[ri]) };
        if c >= 2 { return RowState::Sat; }
        let p = self.rhs[ri] ^ pr;
        if c == 0 {
            return if p { RowState::Conflict } else { RowState::Sat };
        }
        let mut last: i32 = 0;
        for &v in self.row(ri) {
            if assigns[v as usize] == 0 { last = v as i32; break; }
        }
        if last == 0 { return RowState::Sat; }
        RowState::Unit(if p { last } else { -last })
    }

    /// Explanation clause for a conflict on row `r`: every literal false under
    /// the current assignment.
    pub fn explain_conflict(&self, r: u32, assigns: &[i8], out: &mut Vec<i32>) {
        out.clear();
        for &v in self.row(r as usize) {
            if std::env::var_os("XS_DEBUG").is_some() && assigns[v as usize] == 0 {
                eprintln!("HOLE-CONFL row={} var={}", r, v);
            }
            out.push(if assigns[v as usize] > 0 { -(v as i32) } else { v as i32 });
        }
    }

    /// Explanation for propagating `lit` from row `r`: all other literals are
    /// false under the current assignment, then `lit` itself last.
    pub fn explain_unit(&self, r: u32, lit: i32, assigns: &[i8], out: &mut Vec<i32>) {
        out.clear();
        let lv = lit.unsigned_abs();
        for &v in self.row(r as usize) {
            if v == lv { continue; }
            if std::env::var_os("XS_DEBUG").is_some() && assigns[v as usize] == 0 {
                eprintln!("HOLE-UNIT row={} var={} lit={}", r, v, lit);
            }
            out.push(if assigns[v as usize] > 0 { -(v as i32) } else { v as i32 });
        }
        out.push(lit);
    }
}
