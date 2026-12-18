//! Z[omega] and the B_3 block: the Eisenstein classification, the lattice
//! cross-check, the greedy m(N), the hexagonal covering radius, and the division
//! routine.
//!
//! No external crates. No integer division, no Euclidean algorithm, no modulus
//! anywhere in the classification: the prime kinds are decided by searching for an
//! element of the norm, the classification carries exponent vectors and a product of
//! norms, and the greedy adds integers.
//!
//! Every number these functions print is measured here and reproducible by running
//! them: `burhan-eis` prints the classification and m(N), `burhan-eis hex` the
//! covering radius, `burhan-eis div` the division sample, and `burhan-eis greedy <N>`
//! one m(N) row.

use std::collections::HashSet;

const UNITS: [(i64, i64); 6] = [(1, 0), (0, 1), (-1, -1), (-1, 0), (0, -1), (1, 1)];

/// `a^2 - a*b + b^2`, the norm in Z[omega] for `a + b*omega`.
fn norm(a: i64, b: i64) -> i64 {
    a * a - a * b + b * b
}

fn mul(x: (i64, i64), y: (i64, i64)) -> (i64, i64) {
    let (a, b) = x;
    let (c, d) = y;
    (a * c - b * d, a * d + b * c - b * d)
}

fn isqrt(n: i64) -> i64 {
    if n <= 0 {
        return 0;
    }
    let mut x = (n as f64).sqrt() as i64;
    while x * x > n {
        x -= 1;
    }
    while (x + 1) * (x + 1) <= n {
        x += 1;
    }
    x
}

fn primes_up_to(n: usize) -> Vec<usize> {
    let mut s = vec![true; n + 1];
    s[0] = false;
    if n >= 1 {
        s[1] = false;
    }
    let mut i = 2;
    while i * i <= n {
        if s[i] {
            let mut j = i * i;
            while j <= n {
                s[j] = false;
                j += i;
            }
        }
        i += 1;
    }
    (2..=n).filter(|&i| s[i]).collect()
}

/// a+b*w with a^2-a*b+b^2 = p, or None. Multiplication, subtraction and a square
/// root only: no reduction, no division.
fn find_norm(p: i64) -> Option<(i64, i64)> {
    let mut a = 0i64;
    while 3 * a * a <= 4 * p {
        let disc = 4 * p - 3 * a * a;
        let s = isqrt(disc);
        if s * s == disc && ((a + s) & 1) == 0 {
            let b = (a + s) >> 1;
            if norm(a, b) == p {
                return Some((a, b));
            }
        }
        a += 1;
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Ramified,
    Split,
    SplitConj,
    Inert,
}

struct Prime {
    norm: i64,
    kind: Kind,
    name: (i64, i64),
}

fn prime_list(k: i64) -> Vec<Prime> {
    let mut out = vec![Prime { norm: 3, kind: Kind::Ramified, name: (1, -1) }];
    for p in primes_up_to(k as usize) {
        let p = p as i64;
        if p == 3 {
            continue;
        }
        match find_norm(p) {
            Some(e) => {
                out.push(Prime { norm: p, kind: Kind::Split, name: e });
                out.push(Prime {
                    norm: p,
                    kind: Kind::SplitConj,
                    name: (e.0 - e.1, -e.1),
                });
            }
            None => {
                if p * p <= k {
                    out.push(Prime { norm: p * p, kind: Kind::Inert, name: (p, 0) });
                }
            }
        }
    }
    out.sort_by_key(|p| p.norm);
    out
}

/// Every element up to units with norm <= k, as an exponent vector: the state is
/// (next prime index, accumulated norm, Omega). No coordinates anywhere.
fn classify(k: i64, pr: &[Prime]) -> (Vec<u64>, u64) {
    let norms: Vec<i64> = pr.iter().map(|p| p.norm).collect();
    let mut counts = vec![0u64; 64];
    counts[0] = 1;
    let mut total = 1u64;
    let mut stack: Vec<(usize, i64, usize)> = vec![(0, 1, 0)];
    while let Some((start, nrm, om)) = stack.pop() {
        let mut i = start;
        while i < norms.len() {
            let n2 = nrm * norms[i];
            if n2 > k {
                break;
            }
            counts[om + 1] += 1;
            total += 1;
            stack.push((i, n2, om + 1));
            i += 1;
        }
    }
    (counts, total)
}

fn bitmap_size(k: i64) -> (i64, usize) {
    let r = isqrt(4 * k) + 2;
    let w = (2 * r + 1) as usize;
    (r, w)
}

fn idx(a: i64, b: i64, r: i64, w: usize) -> usize {
    (((a + r) as usize) * w) + ((b + r) as usize)
}

fn lattice_bits(k: i64, r: i64, w: usize) -> Vec<u64> {
    let mut bits = vec![0u64; (w * w) / 64 + 2];
    let mut a = -r;
    while a <= r {
        let mut b = -r;
        while b <= r {
            if norm(a, b) <= k {
                let i = idx(a, b, r, w);
                bits[i >> 6] |= 1u64 << (i & 63);
            }
            b += 1;
        }
        a += 1;
    }
    bits
}

fn built_bits(k: i64, pr: &[Prime], r: i64, w: usize) -> (Vec<u64>, u64, u64) {
    let norms: Vec<i64> = pr.iter().map(|p| p.norm).collect();
    let mut bits = vec![0u64; (w * w) / 64 + 2];
    for u in UNITS.iter().chain(std::iter::once(&(0i64, 0i64))) {
        let j = idx(u.0, u.1, r, w);
        bits[j >> 6] |= 1u64 << (j & 63);
    }
    let mut vectors = 0u64;
    let mut stack: Vec<(usize, (i64, i64), i64)> = vec![(0, (1, 0), 1)];
    let mut seen: HashSet<(i64, i64)> = HashSet::new();
    seen.insert((1, 0));
    while let Some((start, el, nrm)) = stack.pop() {
        let mut i = start;
        while i < norms.len() {
            let n2 = nrm * norms[i];
            if n2 > k {
                break;
            }
            let e = mul(el, pr[i].name);
            vectors += 1;
            seen.insert(e);
            for u in UNITS {
                let p = mul(e, u);
                let j = idx(p.0, p.1, r, w);
                bits[j >> 6] |= 1u64 << (j & 63);
            }
            stack.push((i, e, n2));
            i += 1;
        }
    }
    (bits, vectors, seen.len() as u64)
}

fn greedy(n: i64) -> u64 {
    let sumcap = (3 * n + 8) as usize;
    let mut bits = vec![0u64; sumcap / 64 + 2];
    let mut stamp = vec![0u32; sumcap + 2];
    let mut gen: u32 = 1;
    let mut a: Vec<i64> = Vec::new();
    let mut x = 1i64;
    while x <= n {
        let m = a.len();
        let mut ok = true;
        'outer: for i in 0..=m {
            let ai = if i < m { a[i] } else { x };
            for j in i..=m {
                let bj = if j < m { a[j] } else { x };
                let si = (x + ai + bj) as usize;
                if (bits[si >> 6] >> (si & 63)) & 1 == 1 || stamp[si] == gen {
                    ok = false;
                    break 'outer;
                }
                stamp[si] = gen;
            }
        }
        if ok {
            for i in 0..=m {
                let ai = if i < m { a[i] } else { x };
                for j in i..=m {
                    let bj = if j < m { a[j] } else { x };
                    let si = (x + ai + bj) as usize;
                    bits[si >> 6] |= 1u64 << (si & 63);
                }
            }
            a.push(x);
        }
        gen = gen.wrapping_add(1);
        if gen == 0 {
            for v in stamp.iter_mut() {
                *v = 0;
            }
            gen = 1;
        }
        x += 1;
    }
    a.len() as u64
}

/// One m(N) row: the greedy count and m/N^(1/3), which is the density the block
/// tends to.
pub fn greedy_row(n: i64) {
    let m = greedy(n);
    println!("N={} m={} m/N^(1/3)={:.3}", n, m, (m as f64) / (n as f64).powf(1.0 / 3.0));
}

/// The default report: the prime counts by kind, the Omega table from the exponent
/// vectors, the lattice cross-check (missing and extra), and m(N).
pub fn report() {
    for &k in &[1_000i64, 10_000, 100_000, 1_000_000] {
        let pr = prime_list(k);
        let (ram, split, conj, inert) = pr.iter().fold((0, 0, 0, 0), |mut c, p| {
            match p.kind {
                Kind::Ramified => c.0 += 1,
                Kind::Split => c.1 += 1,
                Kind::SplitConj => c.2 += 1,
                Kind::Inert => c.3 += 1,
            }
            c
        });
        let (counts, vectors) = classify(k, &pr);
        let by_omega: Vec<String> = counts
            .iter()
            .enumerate()
            .filter(|(_, &c)| c > 0)
            .map(|(i, c)| format!("{}:{}", i, c))
            .collect();
        let (r, w) = bitmap_size(k);
        let lat = lattice_bits(k, r, w);
        let (built, vecs, distinct) = built_bits(k, &pr, r, w);
        let mut inter = 0u64;
        let mut lbits = 0u64;
        let mut bbits = 0u64;
        for i in 0..lat.len() {
            lbits += lat[i].count_ones() as u64;
            bbits += built[i].count_ones() as u64;
            inter += (lat[i] & built[i]).count_ones() as u64;
        }
        println!(
            "K={} primes={} ramified={} split={} split_conj={} inert={} vectors={} distinct={} repeated={}",
            k,
            pr.len(),
            ram,
            split,
            conj,
            inert,
            vectors,
            distinct,
            vecs + 1 - distinct
        );
        println!(
            "  omega(up to units) {}   total with units and zero {}   nonzero {}",
            by_omega.join(" "),
            6 * vectors + 1,
            6 * vectors
        );
        println!(
            "  lattice {} built {} missing {} extra {}",
            lbits,
            bbits,
            lbits - inter,
            bbits - inter
        );
    }
    for &n in &[1_000i64, 5_000, 20_000, 100_000, 1_000_000, 10_000_000, 100_000_000] {
        greedy_row(n);
    }
}

/// The lattice point `a + b*omega` as a point in the plane, with `omega` at 120
/// degrees from 1.
fn lattice(a: i64, b: i64) -> (f64, f64) {
    let s = 3.0f64.sqrt() / 2.0;
    (a as f64 - 0.5 * b as f64, s * b as f64)
}

fn nearest(px: f64, py: f64, w: i64) -> f64 {
    let mut best = f64::INFINITY;
    for a in -w..=w {
        for b in -w..=w {
            let (lx, ly) = lattice(a, b);
            let d = ((px - lx) * (px - lx) + (py - ly) * (py - ly)).sqrt();
            if d < best {
                best = d;
            }
        }
    }
    best
}

/// The covering radius of the hexagonal lattice, measured, not cited.
///
/// The lattice is Z[w] with w = -1/2 + i*sqrt(3)/2: generated by u = (1,0) and
/// v = (-1/2, sqrt(3)/2). Both have length 1 and the angle between them is 120
/// degrees, so the nearest-neighbour spacing is 1 (|u - v| = sqrt(3), |u| = 1).
///
/// For a fine grid of points over the fundamental parallelogram the nearest lattice
/// point is found by SEARCH over a small window (no division, no solving), and the
/// largest nearest-neighbour distance found is the covering radius, in units of the
/// spacing.
pub fn hex() {
    // the fundamental parallelogram spanned by u and v
    let n = 1200;
    let s = 3.0f64.sqrt() / 2.0;
    let mut worst = 0.0f64;
    let mut at = (0.0f64, 0.0f64);
    for i in 0..=n {
        for j in 0..=n {
            let t = i as f64 / n as f64;
            let u = j as f64 / n as f64;
            let px = t * 1.0 + u * (-0.5);
            let py = t * 0.0 + u * s;
            let d = nearest(px, py, 3);
            if d > worst {
                worst = d;
                at = (px, py);
            }
        }
    }
    println!("samples {}x{} over the fundamental parallelogram", n + 1, n + 1);
    println!("spacing 1 (|u| = |v| = 1, |u-v| = {:.6})", (3.0f64).sqrt());
    println!("max nearest-lattice distance {:.9}", worst);
    println!("at ({:.6}, {:.6})", at.0, at.1);
    println!("1/sqrt(3) = {:.9}", 1.0 / 3.0f64.sqrt());
    println!("difference {:.3e}", (worst - 1.0 / 3.0f64.sqrt()).abs());
    // the centre of a unit equilateral triangle, exactly: (u + (u-v))/3
    let cx = (1.0 + 0.5) / 3.0;
    let cy = (0.0 + s) / 3.0;
    println!("centre of {{0, u, u-v}} = ({:.6}, {:.6}), distance {:.9}", cx, cy, (cx * cx + cy * cy).sqrt());
}

/// `a + b*omega` as a struct, for the division routine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct E {
    a: i64,
    b: i64,
}

impl E {
    fn mul(self, o: E) -> E {
        E {
            a: self.a * o.a - self.b * o.b,
            b: self.a * o.b + self.b * o.a - self.b * o.b,
        }
    }
    fn sub(self, o: E) -> E {
        E { a: self.a - o.a, b: self.b - o.b }
    }
}

/// 4*|a + b*omega|^2 = (2a-b)^2 + 3b^2, exactly, in integers.
fn d4(x: E) -> i64 {
    let t = 2 * x.a - x.b;
    t * t + 3 * x.b * x.b
}

/// The nearest lattice point to beta/alpha, by search over (2*R+1)^2 candidates.
fn divide_window(alpha: E, beta: E, r: i64) -> (E, E, u64) {
    let na = d4(alpha) as f64;
    // beta * conj(alpha), conj(a+bw) = (a-b) + (-b)w
    let ca = E { a: alpha.a - alpha.b, b: -alpha.b };
    let p = beta.mul(ca);
    // coordinates in the basis (1, w): real = x - y/2, imag = y*sqrt(3)/2
    // |alpha|^2 = na/4, and the coefficient of 1 in p is p.a with omega-part p.b,
    // so real(beta/alpha) = (4*p.a - 2*p.b)/na, imag(beta/alpha) = (2*sqrt(3)*p.b)/na
    let re = (4.0 * p.a as f64 - 2.0 * p.b as f64) / na;
    let im = 2.0 * 3.0_f64.sqrt() * p.b as f64 / na;
    let y = 2.0 * im / 3.0_f64.sqrt();
    let x = re + y / 2.0;
    let (cx, cy) = (x.round() as i64, y.round() as i64);
    let mut best = E { a: 0, b: 0 };
    let mut bestd = i64::MAX;
    let mut seen = 0u64;
    let mut qa = cx - r;
    while qa <= cx + r {
        let mut qb = cy - r;
        while qb <= cy + r {
            let q = E { a: qa, b: qb };
            let d = d4(beta.sub(q.mul(alpha)));
            seen += 1;
            if d < bestd {
                bestd = d;
                best = q;
            }
            qb += 1;
        }
        qa += 1;
    }
    (best, beta.sub(best.mul(alpha)), seen)
}

/// Division in Z[omega] by geometry, with no integer division and no modulus.
///
/// q is the nearest lattice point to beta/alpha, found by exhaustive search over a
/// small window of lattice points; r = beta - q*alpha. Every comparison that decides
/// q is exact integer arithmetic on 4*|x|^2; the window is only centred with
/// floating point, and a wrong centre merely widens the window.
pub fn div() {
    let t0 = std::time::Instant::now();
    let mut total: u64 = 0;
    let mut fails: u64 = 0;
    let mut seen_total: u64 = 0;
    let mut worst_num: i64 = 0; // worst 4|r|^2
    let mut worst_den: i64 = 1; // and the 4|alpha|^2 it is measured against
    let mut at_max: u64 = 0;
    let mut mism: u64 = 0; // radius-1 window disagrees with radius-2

    // 1. large sample: alpha over a small range (including small norms), beta wider
    for aa in -12i64..=12 {
        for ab in -12i64..=12 {
            let alpha = E { a: aa, b: ab };
            if alpha.a == 0 && alpha.b == 0 {
                continue;
            }
            let da = d4(alpha);
            for ba in -30i64..=30 {
                for bb in -30i64..=30 {
                    let beta = E { a: ba, b: bb };
                    let (q, r, seen) = divide_window(alpha, beta, 2);
                    let (q1, r1, _) = divide_window(alpha, beta, 1);
                    seen_total += seen;
                    total += 1;
                    if q != q1 || d4(r) != d4(r1) {
                        mism += 1;
                    }
                    let dr = d4(r);
                    if dr >= da {
                        fails += 1;
                        if fails <= 5 {
                            println!(
                                "FAIL alpha=({},{}) beta=({},{}) q=({},{}) r=({},{}) 4|r|^2={} 4|a|^2={}",
                                alpha.a, alpha.b, beta.a, beta.b, q.a, q.b, r.a, r.b, dr, da
                            );
                        }
                    }
                    // track worst ratio 4|r|^2 / 4|alpha|^2 by cross multiplication
                    if dr * worst_den > worst_num * da {
                        worst_num = dr;
                        worst_den = da;
                        at_max = 1;
                    } else if dr * worst_den == worst_num * da && dr > 0 {
                        at_max += 1;
                    }
                }
            }
        }
    }

    // 2. boundary cases, constructed exactly.
    // (i) beta = q*alpha exactly -> r = 0
    let mut exact_ok = 0u64;
    for aa in -6i64..=6 {
        for ab in -6i64..=6 {
            let alpha = E { a: aa, b: ab };
            if alpha.a == 0 && alpha.b == 0 {
                continue;
            }
            for qa in -4i64..=4 {
                for qb in -4i64..=4 {
                    let q = E { a: qa, b: qb };
                    let beta = q.mul(alpha);
                    let (q2, r, _) = divide_window(alpha, beta, 2);
                    if r.a == 0 && r.b == 0 && d4(beta.sub(q2.mul(alpha))) == 0 {
                        exact_ok += 1;
                    } else {
                        fails += 1;
                    }
                }
            }
        }
    }

    // (ii) beta/alpha at a triangle centre: alpha = 3*gamma, beta = gamma*(2+w)
    //      the three nearest lattice points tie and |r| = |alpha|/sqrt(3) exactly.
    let mut centre_ok = 0u64;
    let mut centre_ratio_max: i64 = 0;
    for ga in -8i64..=8 {
        for gb in -8i64..=8 {
            let g = E { a: ga, b: gb };
            if g.a == 0 && g.b == 0 {
                continue;
            }
            let alpha = E { a: 3 * g.a, b: 3 * g.b };
            let beta = g.mul(E { a: 2, b: 1 });
            let (_q, r, _) = divide_window(alpha, beta, 2);
            let da = d4(alpha);
            let dr = d4(r);
            // exact test: |r| = |alpha|/sqrt(3)  <=>  3*4|r|^2 = 4|alpha|^2
            if 3 * dr == da {
                centre_ok += 1;
            } else {
                fails += 1;
                println!("CENTRE FAIL gamma=({},{}) 3*4|r|^2={} 4|a|^2={}", ga, gb, 3 * dr, da);
            }
            if dr > centre_ratio_max {
                centre_ratio_max = dr;
            }
        }
    }

    let ratio = (worst_num as f64 / worst_den as f64).sqrt();
    println!("sample: alpha in [-12,12]^2 \\ 0, beta in [-30,30]^2");
    println!(
        "pairs checked {}  failures {}  exact-lattice cases {}  triangle-centre cases {}",
        total, fails, exact_ok, centre_ok
    );
    println!(
        "window 5x5 = {} candidates per call ({} total); 3x3 window gave a different answer {} times",
        seen_total / total.max(1),
        seen_total,
        mism
    );
    println!(
        "worst |r|/|alpha| = {:.9}   (1/sqrt(3) = 0.577350269, sqrt of 4|r|^2/4|a|^2)",
        ratio
    );
    println!("pairs at the worst ratio: {}", at_max);
    println!("elapsed {:.2}s", t0.elapsed().as_secs_f64());
}
