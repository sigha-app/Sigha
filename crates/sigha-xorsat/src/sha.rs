//! Reduced-round SHA-256 CNF + native-XOR encoder.
//!
//! Instance: one 512-bit block, 448 free message bits, standard padding
//! (W14 = 0x80000000, W15 = 448), standard IV, the output state after `rounds`
//! rounds pinned to the compression of a planted random message, so the
//! instance is guaranteed SAT and the preimage is known.
//!
//! Encoder adapted from the user's own sha256-cms-gauss crate (Nov 30 2026);
//! the symbolic-bit approach is kept so that linear rounds cost zero solver
//! variables and XOR constraints stay native.

pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Cfg {
    pub add_xor: bool,
    pub ch_xor: bool,
    pub maj_xor: bool,
    pub sig_id: bool,
    pub ssig_id: bool,
    pub ff_off: bool,
}

pub const BASE: Cfg = Cfg { add_xor: false, ch_xor: false, maj_xor: false, sig_id: false, ssig_id: false, ff_off: false };
pub const LINEAR: Cfg = Cfg { add_xor: true, ch_xor: true, maj_xor: true, sig_id: false, ssig_id: false, ff_off: false };

#[derive(Clone)]
pub struct Hyb {
    pub add: u64,
    pub ch: u64,
    pub maj: u64,
    pub sig: u64,
    pub ssig: u64,
    pub ff_off: bool,
    pub name: String,
}

impl Hyb {
    pub fn base() -> Hyb {
        Hyb { add: 0, ch: 0, maj: 0, sig: 0, ssig: 0, ff_off: false, name: "base".into() }
    }
    pub fn linear() -> Hyb {
        Hyb { add: u64::MAX, ch: u64::MAX, maj: u64::MAX, sig: 0, ssig: 0, ff_off: false, name: "linear".into() }
    }
    /// rounds in `mask` are fully standard, every other round is linear
    pub fn std_rounds(mask: u64, name: &str) -> Hyb {
        Hyb { add: !mask, ch: !mask, maj: !mask, sig: 0, ssig: 0, ff_off: false, name: name.into() }
    }
    pub fn at(&self, t: usize) -> Cfg {
        let m = |b: u64| (b >> (t % 64)) & 1 == 1;
        Cfg { add_xor: m(self.add), ch_xor: m(self.ch), maj_xor: m(self.maj), sig_id: m(self.sig), ssig_id: m(self.ssig), ff_off: self.ff_off }
    }
    pub fn n_std(&self) -> u32 {
        (0..64).filter(|&t| { let c = self.at(t); !c.add_xor && !c.ch_xor && !c.maj_xor }).count() as u32
    }
}

fn rotr(x: u32, n: u32) -> u32 { x.rotate_right(n) }
fn bsig0(x: u32, c: &Cfg) -> u32 { if c.sig_id { x } else { rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22) } }
fn bsig1(x: u32, c: &Cfg) -> u32 { if c.sig_id { x } else { rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25) } }
fn ssig0(x: u32, c: &Cfg) -> u32 { if c.ssig_id { x } else { rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3) } }
fn ssig1(x: u32, c: &Cfg) -> u32 { if c.ssig_id { x } else { rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10) } }
fn chf(e: u32, f: u32, g: u32, c: &Cfg) -> u32 { if c.ch_xor { e ^ f ^ g } else { (e & f) ^ (!e & g) } }
fn majf(a: u32, b: u32, cc: u32, c: &Cfg) -> u32 { if c.maj_xor { a ^ b ^ cc } else { (a & b) ^ (a & cc) ^ (b & cc) } }
fn addw(x: u32, y: u32, c: &Cfg) -> u32 { if c.add_xor { x ^ y } else { x.wrapping_add(y) } }

/// word-level reference implementation of the (possibly modified) compression
pub fn hash_ref(rounds: usize, msg: &[u32; 16], h: &Hyb) -> [u32; 8] {
    let mut w = [0u32; 64];
    w[..16].copy_from_slice(msg);
    for t in 16..rounds.max(16) {
        let c = h.at(t);
        let s0 = ssig0(w[t - 15], &c);
        let s1 = ssig1(w[t - 2], &c);
        w[t] = addw(addw(addw(s1, w[t - 7], &c), s0, &c), w[t - 16], &c);
    }
    let mut s = IV;
    for t in 0..rounds {
        let c = h.at(t);
        let (a, b, cc, d, e, f, g, hh) = (s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
        let t1 = addw(addw(addw(addw(hh, bsig1(e, &c), &c), chf(e, f, g, &c), &c), K[t], &c), w[t], &c);
        let t2 = addw(bsig0(a, &c), majf(a, b, cc, &c), &c);
        s = [addw(t1, t2, &c), a, b, cc, addw(d, t1, &c), e, f, g];
    }
    if h.ff_off { return s; }
    let mut o = [0u32; 8];
    for i in 0..8 { o[i] = s[i].wrapping_add(IV[i]); }
    o
}

pub fn sha256_known_vector() -> bool {
    // "abc"
    let mut m = [0u32; 16];
    let b = b"abc";
    m[0] = ((b[0] as u32) << 24) | ((b[1] as u32) << 16) | ((b[2] as u32) << 8) | 0x80;
    m[15] = 24;
    let h = hash_ref(64, &m, &Hyb::base());
    h == [0xba7816bfu32, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
}

// ---------------------------------------------------------------- symbolic bit

#[derive(Clone, PartialEq, Debug)]
pub struct Bit { pub vars: Vec<u32>, pub konst: bool }

fn b_const(c: bool) -> Bit { Bit { vars: Vec::new(), konst: c } }
fn b_var(v: u32) -> Bit { Bit { vars: vec![v], konst: false } }
fn b_xor(a: &Bit, b: &Bit) -> Bit {
    let mut out = Vec::with_capacity(a.vars.len() + b.vars.len());
    let (mut i, mut j) = (0, 0);
    while i < a.vars.len() || j < b.vars.len() {
        if i < a.vars.len() && (j == b.vars.len() || a.vars[i] < b.vars[j]) { out.push(a.vars[i]); i += 1; }
        else if j < b.vars.len() && (i == a.vars.len() || b.vars[j] < a.vars[i]) { out.push(b.vars[j]); j += 1; }
        else { i += 1; j += 1; }
    }
    Bit { vars: out, konst: a.konst ^ b.konst }
}

type BWord = [Bit; 32];

fn bw_const(x: u32) -> BWord { let mut w: Vec<Bit> = Vec::new(); for i in 0..32 { w.push(b_const((x >> i) & 1 == 1)); } w.try_into().unwrap() }
fn bw_rot(w: &BWord, r: usize) -> BWord { let mut o: Vec<Bit> = Vec::new(); for i in 0..32 { o.push(w[(i + r) % 32].clone()); } o.try_into().unwrap() }
fn bw_shr(w: &BWord, s: usize) -> BWord { let mut o: Vec<Bit> = Vec::new(); for i in 0..(32 - s) { o.push(w[i + s].clone()); } for _ in 0..s { o.push(b_const(false)); } o.try_into().unwrap() }
fn bw_xor(a: &BWord, b: &BWord) -> BWord { let mut o: Vec<Bit> = Vec::new(); for i in 0..32 { o.push(b_xor(&a[i], &b[i])); } o.try_into().unwrap() }
fn bw_xor3(a: &BWord, b: &BWord, d: &BWord) -> BWord { bw_xor(&bw_xor(a, b), d) }

// ---------------------------------------------------------------- encoder

pub struct Enc {
    pub add_dump: Option<std::fs::File>,
    pub nvar: u32,
    pub clauses: Vec<Vec<i32>>,
    pub xors: Vec<(Vec<i32>, bool)>, // XOR of signed lits = true  (DIMACS 'x' convention)
    pub msg_vars: Vec<u32>,
    pub rounds: usize,
    pub target: [u32; 8],
}

const TLIT: i32 = i32::MAX - 1;
const FLIT: i32 = -(i32::MAX - 1);

fn lit_bit(l: i32) -> Bit {
    if l == FLIT { b_const(false) } else if l == TLIT { b_const(true) }
    else if l > 0 { b_var(l as u32) } else { Bit { vars: vec![(-l) as u32], konst: true } }
}

impl Enc {
    fn new() -> Self {
        let add_dump = std::env::var("XS_ADD_DUMP").ok().map(|p| std::fs::File::create(p).expect("XS_ADD_DUMP create"));
        Enc { add_dump, nvar: 0, clauses: Vec::new(), xors: Vec::new(), msg_vars: Vec::new(), rounds: 0, target: [0; 8] }
    }
    fn fresh(&mut self) -> u32 { self.nvar += 1; self.nvar }

    fn materialize(&mut self, b: &Bit) -> i32 {
        if b.vars.is_empty() { return if b.konst { TLIT } else { FLIT }; }
        if b.vars.len() == 1 { return if b.konst { -(b.vars[0] as i32) } else { b.vars[0] as i32 }; }
        let v = self.fresh();
        let mut lits: Vec<i32> = b.vars.iter().map(|&x| x as i32).collect();
        lits.push(v as i32);
        self.xors.push((lits, b.konst));
        v as i32
    }

    fn xor2(&mut self, a: i32, b: i32) -> i32 {
        if a == FLIT { return b; } if a == TLIT { return -b; }
        if b == FLIT { return a; } if b == TLIT { return -a; }
        if a == b { return FLIT; } if a == -b { return TLIT; }
        let o = self.fresh() as i32;
        self.xors.push((vec![a, b, o], false));
        o
    }

    /// xor of three literals as one native XOR row (constant folded).
    fn xor3(&mut self, a: i32, b: i32, c: i32) -> i32 {
        let mut lits: Vec<i32> = Vec::with_capacity(3);
        let mut rhs = false;
        for l in [a, b, c] {
            if l == FLIT { continue; }
            if l == TLIT { rhs = !rhs; continue; }
            lits.push(l);
        }
        match lits.len() {
            0 => if rhs { TLIT } else { FLIT },
            1 => if rhs { -lits[0] } else { lits[0] },
            2 => { let o = self.xor2(lits[0], lits[1]); if rhs { -o } else { o } }
            _ => {
                let o = self.fresh() as i32;
                lits.push(o);
                self.xors.push((lits, rhs));
                o
            }
        }
    }

    /// majority of three literals, 6 ternary clauses, one fresh variable.
    /// Constant and repeated arguments fold away, so the carry chain costs no
    /// extra variables beyond the carry itself.
    fn maj3(&mut self, a: i32, b: i32, c: i32) -> i32 {
        let (mut nt, mut nf) = (0, 0);
        let mut v: Vec<i32> = Vec::with_capacity(3);
        for l in [a, b, c] {
            if l == TLIT { nt += 1; } else if l == FLIT { nf += 1; } else { v.push(l); }
        }
        if nt >= 2 { return TLIT; }
        if nf >= 2 { return FLIT; }
        if nt == 1 && nf == 1 { return v[0]; }
        if nt == 1 { return self.or2(v[0], v[1]); }
        if nf == 1 { return self.and2(v[0], v[1]); }
        let (a, b, c) = (v[0], v[1], v[2]);
        if a == b { return a; }
        if a == -b { return c; }
        if a == c { return a; }
        if b == c { return b; }
        if b == -c { return a; }
        let o = self.fresh() as i32;
        self.clauses.push(vec![-a, -b, o]);
        self.clauses.push(vec![-a, -c, o]);
        self.clauses.push(vec![-b, -c, o]);
        self.clauses.push(vec![a, b, -o]);
        self.clauses.push(vec![a, c, -o]);
        self.clauses.push(vec![b, c, -o]);
        o
    }

    fn and2(&mut self, a: i32, b: i32) -> i32 {
        if a == FLIT || b == FLIT { return FLIT; }
        if a == TLIT { return b; } if b == TLIT { return a; }
        if a == b { return a; }
        if a == -b { return FLIT; }
        let o = self.fresh() as i32;
        self.clauses.push(vec![-a, -b, o]);
        self.clauses.push(vec![a, -o]);
        self.clauses.push(vec![b, -o]);
        o
    }
    fn or2(&mut self, a: i32, b: i32) -> i32 {
        if a == TLIT || b == TLIT { return TLIT; }
        if a == FLIT { return b; } if b == FLIT { return a; }
        if a == b { return a; } if a == -b { return TLIT; }
        let o = self.fresh() as i32;
        self.clauses.push(vec![a, b, -o]);
        self.clauses.push(vec![-a, o]);
        self.clauses.push(vec![-b, o]);
        o
    }

    /// Carry-chain lookahead: two-bit shortcuts that let a carry cross two
    /// bit positions in one propagation step instead of two. Both clauses are
    /// consequences of the adder, so the model set does not change.
    ///   (a_i & b_i & p_{i+1}) -> c_{i+2}   and   (p_i & p_{i+1} & c_i) -> c_{i+2}
    /// where p = a^b. Off unless XS_LA >= 2.
    fn carry_lookahead(&mut self, rec: &[(i32, i32, i32)], carries: &[i32]) {
        let mode: i32 = std::env::var("XS_LA").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
        if mode < 2 { return; }
        let konst = |l: i32| l == FLIT || l == TLIT;
        for i in 0..31 {
            let (la, lb, t1) = rec[i];
            let t2 = rec[i + 1].2;
            let c1 = carries[i];
            let c2 = carries[i + 2];
            if !konst(la) && !konst(lb) && !konst(t2) && !konst(c2) {
                self.clauses.push(vec![-la, -lb, -t2, c2]);
            }
            if !konst(t1) && !konst(t2) && !konst(c1) && !konst(c2) {
                self.clauses.push(vec![-t1, -t2, -c1, c2]);
            }
        }
    }

    fn w_add(&mut self, a: &BWord, b: &BWord, c: &Cfg) -> BWord {
        if c.add_xor { return bw_xor(a, b); }
        // carry chain of this adder, recorded so lookahead clauses can be added
        let mut o: Vec<Bit> = Vec::new();
        let mut carry: i32 = FLIT;
        let mut rec: Vec<(i32, i32, i32)> = Vec::new(); // (a_i, b_i, a_i^b_i)
        let mut carries: Vec<i32> = Vec::with_capacity(33);
        let mut dmp: Vec<(i32, i32, i32)> = Vec::new(); // (la, lb, sum) for XS_ADD_DUMP
        carries.push(FLIT);
        for i in 0..32 {
            let la = self.materialize(&a[i]);
            let lb = self.materialize(&b[i]);
            let t = self.xor2(la, lb);
            let sum = self.xor2(t, carry);
            o.push(lit_bit(sum));
            let u = self.and2(la, lb);
            let v = self.and2(t, carry);
            carry = self.or2(u, v);
            rec.push((la, lb, t));
            carries.push(carry);
            dmp.push((la, lb, sum));
        }
        self.carry_lookahead(&rec, &carries);
        if let Some(f) = self.add_dump.as_mut() {
            use std::io::Write;
            let la: Vec<String> = dmp.iter().map(|x| x.0.to_string()).collect();
            let lb: Vec<String> = dmp.iter().map(|x| x.1.to_string()).collect();
            let ls: Vec<String> = dmp.iter().map(|x| x.2.to_string()).collect();
            writeln!(f, "A {} ; {} ; {}", la.join(","), lb.join(","), ls.join(",")).ok();
        }
        o.try_into().unwrap()
    }
    fn w_ch(&mut self, e: &BWord, f: &BWord, g: &BWord, c: &Cfg) -> BWord {
        if c.ch_xor { return bw_xor3(e, f, g); }
        let t = bw_xor(f, g);
        let mut u: Vec<Bit> = Vec::new();
        for i in 0..32 {
            let le = self.materialize(&e[i]);
            let lt = self.materialize(&t[i]);
            let r = self.and2(le, lt);
            u.push(lit_bit(r));
        }
        bw_xor(g, &u.try_into().unwrap())
    }
    fn w_maj(&mut self, a: &BWord, b: &BWord, cc: &BWord, c: &Cfg) -> BWord {
        if c.maj_xor { return bw_xor3(a, b, cc); }
        let t = bw_xor(a, b);
        let mut o: Vec<Bit> = Vec::new();
        for i in 0..32 {
            let la = self.materialize(&a[i]);
            let lb = self.materialize(&b[i]);
            let u = self.and2(la, lb);
            let lt = self.materialize(&t[i]);
            let lc = self.materialize(&cc[i]);
            let w2 = self.and2(lt, lc);
            let v = self.or2(u, w2);
            o.push(lit_bit(v));
        }
        o.try_into().unwrap()
    }

    fn pin(&mut self, b: &Bit, tv: bool) {
        let want = b.konst ^ tv;
        if b.vars.is_empty() { if want { self.clauses.push(vec![]); } return; }
        if b.vars.len() == 1 {
            let l = b.vars[0] as i32;
            self.clauses.push(vec![if want { l } else { -l }]);
            return;
        }
        let lits: Vec<i32> = b.vars.iter().map(|&x| x as i32).collect();
        self.xors.push((lits, want));
    }
}

pub fn encode(rounds: usize, target: &[u32; 8], h: &Hyb) -> Enc {
    let mut e = Enc::new();
    e.rounds = rounds;
    e.target = *target;
    let mut w: Vec<BWord> = Vec::with_capacity(64);
    for _ in 0..16 {
        let mut word: Vec<Bit> = Vec::new();
        for _ in 0..32 { let v = e.fresh(); e.msg_vars.push(v); word.push(b_var(v)); }
        w.push(word.try_into().unwrap());
    }
    // all 512 message bits are free (no padding constraints); the planted
    // message is a full 512-bit block and hash_ref hashes exactly those words.
    for t in 16..rounds.max(16) {
        let c = h.at(t);
        let a = bw_xor3(&bw_rot(&w[t - 2], 17), &bw_rot(&w[t - 2], 19), &bw_shr(&w[t - 2], 10));
        let a = if c.ssig_id { w[t - 2].clone() } else { a };
        let b = w[t - 7].clone();
        let d = bw_xor3(&bw_rot(&w[t - 15], 7), &bw_rot(&w[t - 15], 18), &bw_shr(&w[t - 15], 3));
        let d = if c.ssig_id { w[t - 15].clone() } else { d };
        let f = w[t - 16].clone();
        let s1 = e.w_add(&a, &b, &c);
        let s2 = e.w_add(&d, &f, &c);
        let wt = e.w_add(&s1, &s2, &c);
        w.push(wt);
    }
    let mut s: Vec<BWord> = IV.iter().map(|&x| bw_const(x)).collect();
    for t in 0..rounds {
        let c = h.at(t);
        let (a, b, cc, d, f, g, hh) = (s[0].clone(), s[1].clone(), s[2].clone(), s[3].clone(), s[5].clone(), s[6].clone(), s[7].clone());
        let ee = s[4].clone();
        let bs1 = if c.sig_id { ee.clone() } else { bw_xor3(&bw_rot(&ee, 6), &bw_rot(&ee, 11), &bw_rot(&ee, 25)) };
        let ch = e.w_ch(&ee, &f, &g, &c);
        let kc = bw_const(K[t]);
        let bs0 = if c.sig_id { a.clone() } else { bw_xor3(&bw_rot(&a, 2), &bw_rot(&a, 13), &bw_rot(&a, 22)) };
        let mj = e.w_maj(&a, &b, &cc, &c);
        let p1 = e.w_add(&hh, &bs1, &c);
        let p2 = e.w_add(&p1, &ch, &c);
        let p3 = e.w_add(&p2, &kc, &c);
        let t1 = e.w_add(&p3, &w[t], &c);
        let t2 = e.w_add(&bs0, &mj, &c);
        let na = e.w_add(&t1, &t2, &c);
        let ne = e.w_add(&d, &t1, &c);
        s = vec![na, a, b, cc, ne, ee, f, g];
    }
    let out: Vec<BWord> = if h.ff_off { s } else {
        let c = BASE;
        let mut o = Vec::new();
        for i in 0..8 { o.push(e.w_add(&bw_const(IV[i]), &s[i], &c)); }
        o
    };
    if std::env::var("XS_GEN_NO_TARGET").is_err() {
        for (i, word) in out.iter().enumerate() {
            for b in 0..32 { e.pin(&word[b], (target[i] >> b) & 1 == 1); }
        }
    }
    e
}

/// Convert every native XOR into a Tseitin chain of 4-clause xor2 gates.
/// Same Boolean function, pure CNF, for CDCL-only solvers.
pub fn expand_xors(e: &Enc) -> (u32, Vec<Vec<i32>>) {
    let mut nvar = e.nvar;
    let mut clauses = e.clauses.clone();
    for (lits, rhs) in &e.xors {
        // XOR(lits) = rhs.  Reduce: negate first lit if rhs == false.
        let mut ls: Vec<i32> = lits.clone();
        if !*rhs { ls[0] = -ls[0]; }
        // chain: acc = l1 ^ l2 ^ ... ^ lk  (must be true)
        let mut acc = ls[0];
        for &l in &ls[1..] {
            nvar += 1;
            let o = nvar as i32;
            // o = acc ^ l
            clauses.push(vec![acc, l, -o]);
            clauses.push(vec![-acc, -l, -o]);
            clauses.push(vec![acc, -l, o]);
            clauses.push(vec![-acc, l, o]);
            acc = o;
        }
        clauses.push(vec![acc]);
    }
    (nvar, clauses)
}

pub fn write_dimacs(path: &std::path::Path, nvar: u32, clauses: &[Vec<i32>], xors: &[(Vec<i32>, bool)]) -> std::io::Result<()> {
    use std::io::Write;
    let mut f = std::io::BufWriter::new(std::fs::File::create(path)?);
    writeln!(f, "p cnf {} {}", nvar, clauses.len() + xors.len())?;
    for (lits, rhs) in xors {
        write!(f, "x")?;
        for (i, l) in lits.iter().enumerate() {
            let l = if !*rhs && i == 0 { -*l } else { *l };
            write!(f, "{} ", l)?;
        }
        writeln!(f, "0")?;
    }
    for c in clauses {
        for &l in c { write!(f, "{} ", l)?; }
        writeln!(f, "0")?;
    }
    Ok(())
}

/// check a full assignment (index 0 unused, 1..=nvar) against the formula
pub fn check_model(nvar: u32, clauses: &[Vec<i32>], xors: &[(Vec<i32>, bool)], val: &[bool]) -> Result<(), String> {
    if val.len() < nvar as usize + 1 {
        return Err(format!("model shorter than nvar+1 ({} < {})", val.len(), nvar as usize + 1));
    }
    for (i, c) in clauses.iter().enumerate() {
        let mut ok = false;
        for &l in c {
            let v = val[l.unsigned_abs() as usize];
            if (l > 0) == v { ok = true; break; }
        }
        if !ok { return Err(format!("clause {} unsatisfied: {:?}", i, c)); }
    }
    for (i, (lits, rhs)) in xors.iter().enumerate() {
        let mut p = false;
        for &l in lits {
            let v = val[l.unsigned_abs() as usize];
            p ^= if l > 0 { v } else { !v };
        }
        if p != *rhs { return Err(format!("xor {} unsatisfied", i)); }
    }
    Ok(())
}
