#[path = "bidi_data.rs"]
mod data;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    L, R, AL, EN, ES, ET, AN, CS, NSM, BN, B, S, WS, ON,
    LRE, LRO, RLE, RLO, PDF, LRI, RLI, FSI, PDI,
}
use Class::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bracket {
    None,
    Open(u32),
    Close(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dir {
    Ltr,
    Rtl,
    Auto,
}

pub fn class_of(c: char) -> Class {
    let cp = c as u32;
    if cp < 0x80 {
        
        return match c {
            '\u{0}'..='\u{8}' | '\u{E}'..='\u{1B}' | '\u{7F}' => BN,
            '\t' | '\u{B}' | '\u{1F}' => S,
            '\n' | '\r' | '\u{1C}'..='\u{1E}' => B,
            '\u{C}' | ' ' => WS,
            '0'..='9' => EN,
            '+' | '-' => ES,
            '#' | '$' | '%' => ET,
            ',' | '.' | '/' | ':' => CS,
            'A'..='Z' | 'a'..='z' => L,
            _ => ON,
        };
    }
    let t = data::CLASS_RANGES;
    // The first range that does not end before `cp`, taken by `get`: either it
    // holds `cp` and its class is the answer, or no range does and the answer is
    // L. The walk is a binary search, so the cost is the same as the lookup it
    // replaces.
    let i = t.partition_point(|&(_, end, _)| end < cp);
    match t.get(i) {
        Some(&(start, end, class)) if cp >= start && cp <= end => class,
        _ => L,
    }
}

pub fn bracket_of(c: char) -> Bracket {
    let cp = c as u32;
    let i = data::BRACKETS.partition_point(|e| e.0 < cp);
    match data::BRACKETS.get(i) {
        Some(&(key, pair, open)) if key == cp => {
            if open {
                Bracket::Open(canon_bracket(cp))
            } else {
                Bracket::Close(canon_bracket(pair))
            }
        }
        _ => Bracket::None,
    }
}

fn canon_bracket(cp: u32) -> u32 {
    match cp {
        0x2329 => 0x3008,
        0x232A => 0x3009,
        x => x,
    }
}

pub fn mirror(c: char) -> Option<char> {
    let cp = c as u32;
    let i = data::MIRROR.partition_point(|e| e.0 < cp);
    data::MIRROR
        .get(i)
        .filter(|e| e.0 == cp)
        .and_then(|e| char::from_u32(e.1))
}

fn is_removed(c: Class) -> bool {
    matches!(c, LRE | RLE | LRO | RLO | PDF | BN)
}
fn is_isolate_init(c: Class) -> bool {
    matches!(c, LRI | RLI | FSI)
}
fn is_ni(c: Class) -> bool {
    matches!(c, B | S | WS | ON | FSI | LRI | RLI | PDI)
}

const MAX_DEPTH: usize = 125;

pub struct Resolved {
    pub para_level: u8,
    
    pub levels: Vec<Option<u8>>,
}

fn match_isolates(cls: &[Class]) -> (Vec<Option<usize>>, Vec<Option<usize>>) {
    let n = cls.len();
    let mut pdi_of = vec![None; n];
    let mut init_of = vec![None; n];
    let mut stack: Vec<usize> = Vec::new();
    for (i, &c) in cls.iter().enumerate() {
        if is_isolate_init(c) {
            stack.push(i);
        } else if c == PDI
            && let Some(s) = stack.pop() {
                // The two entries are the pair's two ends: the initiator's
                // matching PDI and the PDI's initiator. Both are indexes this
                // walk has already been through, so both are in range.
                if let (Some(p), Some(q)) = (pdi_of.get_mut(s), init_of.get_mut(i)) {
                    *p = Some(i);
                    *q = Some(s);
                }
            }
    }
    (pdi_of, init_of)
}

fn first_strong(cls: &[Class], pdi_of: &[Option<usize>], start: usize, end: usize) -> Option<u8> {
    debug_assert!(end <= cls.len() && end <= pdi_of.len());
    let mut i = start;
    while i < end {
        match cls.get(i).copied() {
            Some(L) => return Some(0),
            Some(R) | Some(AL) => return Some(1),
            Some(LRI) | Some(RLI) | Some(FSI) => {
                // An isolate initiator's matching PDI, which `match_isolates`
                // recorded in the same index space.
                i = pdi_of.get(i).copied().flatten()?;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// The direction P2 and P3 give a paragraph: the first strong character decides,
/// and a paragraph with no strong character is Ltr.
///
/// This is the same decision `resolve` makes when it is handed `Dir::Auto`; it is
/// exposed so a caller that only needs the direction can ask for it instead of
/// running the whole algorithm - or, which is what the window did, counting
/// characters and comparing the totals.
pub fn paragraph_dir(text: &str) -> Dir {
    strong_dir(text).unwrap_or(Dir::Ltr)
}

/// P2's answer, or `None` when the paragraph has none: a run of numbers,
/// punctuation and spaces has no strong character, and a caller that is
/// deciding something larger than one paragraph - which way a whole document
/// runs, say - has to be able to tell "this paragraph is left to right" from
/// "this paragraph did not say".
pub fn strong_dir(text: &str) -> Option<Dir> {
    let cls: Vec<Class> = text.chars().map(class_of).collect();
    let (pdi_of, _) = match_isolates(&cls);
    match first_strong(&cls, &pdi_of, 0, cls.len()) {
        Some(1) => Some(Dir::Rtl),
        Some(_) => Some(Dir::Ltr),
        None => None,
    }
}

#[allow(clippy::unwrap_used)]
pub fn resolve(cls: &[Class], br: &[Bracket], dir: Dir) -> Resolved {
    debug_assert_eq!(br.len(), cls.len(), "resolve: one bracket per class");
    let n = cls.len();
    let (pdi_of, init_of) = match_isolates(cls);
    let para = match dir {
        Dir::Ltr => 0,
        Dir::Rtl => 1,
        Dir::Auto => first_strong(cls, &pdi_of, 0, n).unwrap_or(0),
    };

    let mut cur: Vec<Class> = cls.to_vec(); 
    let mut lvl: Vec<u8> = vec![para; n];
    #[derive(Clone, Copy)]
    struct St {
        level: u8,
        ovr: Option<Class>,
        iso: bool,
    }
    // The stack is never empty. The frame below is the paragraph's own state: it
    // is pushed here, the unconditional pop further down is guarded by
    // `stack.len() >= 2`, and the other pops stop at an iso frame that was
    // pushed above it. That is the rule the reads below each rely on: seven of
    // `stack.last()` and two of `seq.last()`, nine in all, counted with
    // `git grep -c 'stack\.last()\.unwrap()' 02c61ec -- '*.rs'` and the same
    // command for `seq`. It was written down nowhere. Naming the frame makes the
    // reads total instead of nine separate bets on the same unwritten habit.
    let base = St { level: para, ovr: None, iso: false };
    let mut stack: Vec<St> = Vec::with_capacity(MAX_DEPTH + 2);
    stack.push(base);
    let (mut ov_iso, mut ov_emb, mut valid_iso) = (0usize, 0usize, 0usize);
    let next_level = |l: u8, rtl: bool| -> u8 {
        if rtl {
            (l + 1) | 1
        } else {
            (l + 2) & !1
        }
    };
    for (i, &c) in cls.iter().enumerate().take(n) {
        match c {
            RLE | LRE | RLO | LRO => {
                let top = stack.last().copied().unwrap_or(base);
                if let Some(slot) = lvl.get_mut(i) {
                    *slot = top.level;
                }
                let nl = next_level(top.level, matches!(c, RLE | RLO));
                if (nl as usize) <= MAX_DEPTH && ov_iso == 0 && ov_emb == 0 {
                    let ovr = match c {
                        RLO => Some(R),
                        LRO => Some(L),
                        _ => { sigha_base::law!(catchall); None },
                    };
                    stack.push(St { level: nl, ovr, iso: false });
                } else if ov_iso == 0 {
                    ov_emb += 1;
                }
            }
            RLI | LRI | FSI => {
                let top = stack.last().copied().unwrap_or(base);
                if let Some(slot) = lvl.get_mut(i) {
                    *slot = top.level;
                }
                if let (Some(o), Some(slot)) = (top.ovr, cur.get_mut(i)) {
                    *slot = o;
                }
                let rtl = match c {
                    RLI => true,
                    LRI => false,
                    _ => {
                        let end = pdi_of.get(i).copied().flatten().unwrap_or(n);
                        first_strong(cls, &pdi_of, i + 1, end) == Some(1)
                    }
                };
                let nl = next_level(top.level, rtl);
                if (nl as usize) <= MAX_DEPTH && ov_iso == 0 && ov_emb == 0 {
                    valid_iso += 1;
                    stack.push(St { level: nl, ovr: None, iso: true });
                } else {
                    ov_iso += 1;
                }
            }
            PDI => {
                if ov_iso > 0 {
                    ov_iso -= 1;
                } else if valid_iso > 0 {
                    ov_emb = 0;
                    while !stack.last().copied().unwrap_or(base).iso {
                        stack.pop();
                    }
                    stack.pop();
                    valid_iso -= 1;
                }
                let top = stack.last().copied().unwrap_or(base);
                if let Some(slot) = lvl.get_mut(i) {
                    *slot = top.level;
                }
                if let (Some(o), Some(slot)) = (top.ovr, cur.get_mut(i)) {
                    *slot = o;
                }
            }
            PDF => {
                let top = stack.last().copied().unwrap_or(base);
                if let Some(slot) = lvl.get_mut(i) {
                    *slot = top.level;
                }
                if ov_iso > 0 {
                } else if ov_emb > 0 {
                    ov_emb -= 1;
                } else if !top.iso && stack.len() >= 2 {
                    stack.pop();
                }
            }
            B => {
                if let Some(slot) = lvl.get_mut(i) {
                    *slot = para;
                }
            }
            BN => {
                let level = stack.last().copied().unwrap_or(base).level;
                if let Some(slot) = lvl.get_mut(i) {
                    *slot = level;
                }
            }
            _ => {
                let top = stack.last().copied().unwrap_or(base);
                if let Some(slot) = lvl.get_mut(i) {
                    *slot = top.level;
                }
                if let (Some(o), Some(slot)) = (top.ovr, cur.get_mut(i)) {
                    *slot = o;
                }
            }
        }
    }

    // The positions that survive the removed classes, in order.
    let kept: Vec<usize> = cls
        .iter()
        .enumerate()
        .take(n)
        .filter(|&(_, &c)| !is_removed(c))
        .map(|(i, _)| i)
        .collect();
    
    let mut runs: Vec<(usize, usize)> = Vec::new();
    let mut s = 0;
    for k in 1..=kept.len() {
        let at = |pos: usize| kept.get(pos).and_then(|&i| lvl.get(i)).copied();
        if k == kept.len() || at(k) != at(s) {
            if k > s {
                runs.push((s, k));
            }
            s = k;
        }
    }
    let mut run_starting_at = vec![usize::MAX; n]; 
    for (ri, &(a, _)) in runs.iter().enumerate() {
        if let Some(&i) = kept.get(a)
            && let Some(slot) = run_starting_at.get_mut(i) {
                *slot = ri;
            }
    }
    
    let mut kpos = vec![usize::MAX; n];
    for (k, &i) in kept.iter().enumerate() {
        if let Some(slot) = kpos.get_mut(i) {
            *slot = k;
        }
    }

    let mut out_level: Vec<Option<u8>> = vec![None; n];
    for (ri, &(a, b)) in runs.iter().enumerate() {
        let Some(&first) = kept.get(a) else { continue };
        if cls.get(first) == Some(&PDI) && init_of.get(first).copied().flatten().is_some() {
            continue; 
        }
        
        let mut seq: Vec<usize> = Vec::new(); 
        let mut r = ri;
        while let Some(&(ra, rb)) = runs.get(r) {
            if let Some(part) = kept.get(ra..rb) {
                seq.extend(part.iter().copied());
            }
            // An isolating run continues into the run its last character opens,
            // when that run starts immediately after this one ends.
            let last = seq.last().copied().unwrap_or(first);
            let is_init = cls.get(last).is_some_and(|&c| is_isolate_init(c));
            let paired = pdi_of.get(last).copied().flatten();
            let next_run = paired.map_or(usize::MAX, |p| run_starting_at.get(p).copied().unwrap_or(usize::MAX));
            let last_pos = kpos.get(last).copied().unwrap_or(usize::MAX);
            if !(is_init && next_run != usize::MAX && last_pos + 1 == rb) {
                break;
            }
            r = next_run;
        }
        let _ = b;
        let Some(&level) = seq.first().and_then(|&i| lvl.get(i)) else { continue };
        let first_pos = seq.first().and_then(|&i| kpos.get(i)).copied().unwrap_or(0);
        let before = if first_pos == 0 {
            para
        } else {
            kept.get(first_pos - 1).and_then(|&i| lvl.get(i)).copied().unwrap_or(para)
        };
        let last = seq.last().copied().unwrap_or(first);
        let last_pos = kpos.get(last).copied().unwrap_or(usize::MAX);
        let after = if cls.get(last).is_some_and(|&c| is_isolate_init(c)) || last_pos + 1 >= kept.len() {
            para
        } else {
            kept.get(last_pos + 1).and_then(|&i| lvl.get(i)).copied().unwrap_or(para)
        };
        let sos = if level.max(before) & 1 == 1 { R } else { L };
        let eos = if level.max(after) & 1 == 1 { R } else { L };
        resolve_sequence(&seq, cls, &mut cur, br, level, sos, eos);
        for &i in &seq {
            
            let Some(&c) = cur.get(i) else { continue };
            let l = if level & 1 == 0 {
                match c {
                    R => level + 1,
                    AN | EN => level + 2,
                    _ => level,
                }
            } else {
                match c {
                    L | EN | AN => level + 1,
                    _ => level,
                }
            };
            if let Some(slot) = out_level.get_mut(i) {
                *slot = Some(l);
            }
        }
    }

    let mut trailing = true;
    for (i, &c) in cls.iter().enumerate().rev().take(n) {
        if c == B || c == S {
            if let Some(slot) = out_level.get_mut(i) {
                *slot = Some(para);
            }
            trailing = true;
        } else if matches!(c, WS | FSI | LRI | RLI | PDI) {
            if trailing
                && let Some(slot) = out_level.get_mut(i) {
                    *slot = Some(para);
                }
        } else if is_removed(c) {
            
        } else {
            trailing = false;
        }
    }
    Resolved { para_level: para, levels: out_level }
}

fn resolve_sequence(
    seq: &[usize],
    orig: &[Class],
    cur: &mut [Class],
    br: &[Bracket],
    level: u8,
    sos: Class,
    eos: Class,
) {
    debug_assert!(seq.iter().all(|&i| i < cur.len() && i < br.len()));
    let m = seq.len();
    // The sequence's classes, in the sequence's own order. A position the
    // paragraph does not have means the caller's sequence does not describe this
    // paragraph, and there is nothing to resolve, so the function returns having
    // written nothing rather than reading past the end.
    let mut t: Vec<Class> = Vec::with_capacity(m);
    for &i in seq {
        let Some(&c) = cur.get(i) else { return };
        t.push(c);
    }
    let was_nsm: Vec<bool> = t.iter().map(|&c| c == NSM).collect();

    for k in 0..m {
        if t.get(k) != Some(&NSM) {
            continue;
        }
        // The class before this one: the start-of-sequence class when there is
        // no before, and the previous character's class otherwise.
        let replacement = match k.checked_sub(1).and_then(|p| t.get(p).copied()) {
            None => sos,
            Some(p) if is_isolate_init(p) || p == PDI => ON,
            Some(p) => p,
        };
        if let Some(slot) = t.get_mut(k) {
            *slot = replacement;
        }
    }
    
    let mut last_strong = sos;
    for c in t.iter_mut().take(m) {
        match *c {
            L | R | AL => last_strong = *c,
            EN if last_strong == AL => *c = AN,
            _ => {}
        }
    }
    for c in t.iter_mut() {
        if *c == AL {
            *c = R;
        }
    }
    
    // W4 and W5: a separator between two numbers, or between two numbers of the
    // same kind, becomes a number. The neighbours are read by position because
    // the walk is left to right and a class this loop has just written is what
    // the next step reads.
    for k in 1..m.saturating_sub(1) {
        let Some(&cur) = t.get(k) else { continue };
        let (Some(p), Some(n)) = (k.checked_sub(1).and_then(|i| t.get(i).copied()), t.get(k + 1).copied()) else {
            continue;
        };
        let new = if cur == ES && p == EN && n == EN {
            Some(EN)
        } else if cur == CS && p == n && (p == EN || p == AN) {
            Some(p)
        } else {
            None
        };
        if let Some(v) = new
            && let Some(slot) = t.get_mut(k) {
                *slot = v;
            }
    }
    
    let mut k = 0;
    while k < m {
        if t.get(k) != Some(&ET) {
            k += 1;
            continue;
        }
        let s = k;
        while t.get(k) == Some(&ET) {
            k += 1;
        }
        // A run of European terminators takes the number's class when a number
        // touches it on either side.
        let before = s.checked_sub(1).and_then(|p| t.get(p).copied());
        let after = t.get(k).copied();
        if (before == Some(EN) || after == Some(EN))
            && let Some(run) = t.get_mut(s..k) {
                run.fill(EN);
            }
    }
    
    for c in t.iter_mut() {
        if matches!(*c, ES | ET | CS) {
            *c = ON;
        }
    }
    
    let mut last_strong = sos;
    for c in t.iter_mut().take(m) {
        match *c {
            L | R => last_strong = *c,
            EN if last_strong == L => *c = L,
            _ => {}
        }
    }

    let e = if level & 1 == 1 { R } else { L };
    let strong_of = |c: Class| -> Option<Class> {
        match c {
            L => Some(L),
            R | EN | AN => Some(R),
            _ => None,
        }
    };
    
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    {
        let mut stack: Vec<(u32, usize)> = Vec::new();
        'outer: for (k, &at) in t.iter().enumerate().take(m) {
            if at != ON {
                continue;
            }
            let Some(&b) = seq.get(k).and_then(|&i| br.get(i)) else { continue };
            match b {
                Bracket::Open(id) => {
                    if stack.len() >= 63 {
                        break 'outer;
                    }
                    stack.push((id, k));
                }
                Bracket::Close(id) => {
                    for si in (0..stack.len()).rev() {
                        let Some(&(sid, sk)) = stack.get(si) else { continue };
                        if sid == id {
                            pairs.push((sk, k));
                            stack.truncate(si);
                            break;
                        }
                    }
                }
                Bracket::None => {}
            }
        }
        pairs.sort();
    }
    for &(o, c) in &pairs {
        let mut found_e = false;
        let mut found_opp = false;
        for &cell in t.get(o + 1..c).unwrap_or(&[]) {
            if let Some(s) = strong_of(cell) {
                if s == e {
                    found_e = true;
                    break;
                }
                found_opp = true;
            }
        }
        let set = if found_e {
            Some(e)
        } else if found_opp {
            let mut ctx = sos;
            for &cell in t.get(..o).unwrap_or(&[]).iter().rev() {
                if let Some(s) = strong_of(cell) {
                    ctx = s;
                    break;
                }
            }
            Some(if ctx != e { ctx } else { e })
        } else {
            None
        };
        if let Some(d) = set {
            // The bracket itself and every non-spacing mark that followed it.
            for b in [o, c] {
                if let Some(slot) = t.get_mut(b) {
                    *slot = d;
                }
                let mut k = b + 1;
                while k < m && was_nsm.get(k).copied().unwrap_or(false) {
                    if let Some(slot) = t.get_mut(k) {
                        *slot = d;
                    }
                    k += 1;
                }
            }
        }
    }

    let mut k = 0;
    while k < m {
        if !t.get(k).is_some_and(|&c| is_ni(c)) {
            k += 1;
            continue;
        }
        let s = k;
        while t.get(k).is_some_and(|&c| is_ni(c)) {
            k += 1;
        }
        let side = |c: Class| match c {
            L => L,
            _ => R, 
        };
        let lead = match s.checked_sub(1).and_then(|p| t.get(p).copied()) {
            Some(c) => side(c),
            None => sos,
        };
        let trail = match t.get(k).copied() {
            Some(c) => side(c),
            None => eos,
        };
        let d = if lead == trail { lead } else { e };
        if let Some(run) = t.get_mut(s..k) {
            run.fill(d);
        }
    }
    let _ = orig;
    for (&i, &v) in seq.iter().zip(t.iter()) {
        if let Some(slot) = cur.get_mut(i) {
            *slot = v;
        }
    }
}

pub fn reorder(levels: &[Option<u8>]) -> Vec<usize> {
    
    let mut slots: Vec<(usize, u8)> = levels
        .iter()
        .enumerate()
        .filter_map(|(i, l)| l.map(|l| (i, l)))
        .collect();
    let max = slots.iter().map(|s| s.1).max().unwrap_or(0);
    let min_odd = slots.iter().map(|s| s.1).filter(|l| l & 1 == 1).min();
    let Some(min_odd) = min_odd else {
        return slots.into_iter().map(|s| s.0).collect();
    };
    let mut l = max;
    while l >= min_odd {
        let mut i = 0;
        while i < slots.len() {
            // A run is the stretch of slots at or above this level, reversed in
            // place. Every read of a slot is a `get`, and the run is a `get_mut`
            // over the range the walk just measured.
            if slots.get(i).is_some_and(|s| s.1 >= l) {
                let s = i;
                while slots.get(i).is_some_and(|s| s.1 >= l) {
                    i += 1;
                }
                if let Some(run) = slots.get_mut(s..i) {
                    run.reverse();
                }
            } else {
                i += 1;
            }
        }
        if l == 0 {
            break;
        }
        l -= 1;
    }
    slots.into_iter().map(|s| s.0).collect()
}

pub fn resolve_str(text: &str, dir: Dir) -> Vec<(std::ops::Range<usize>, Resolved)> {
    let chars: Vec<char> = text.chars().collect();
    let cls: Vec<Class> = chars.iter().map(|&c| class_of(c)).collect();
    let br: Vec<Bracket> = chars.iter().map(|&c| bracket_of(c)).collect();
    let mut out = Vec::new();
    let mut s = 0;
    for (i, &c) in cls.iter().enumerate() {
        if c == B || i + 1 == chars.len() {
            if let (Some(cs), Some(bs)) = (cls.get(s..i + 1), br.get(s..i + 1)) {
                out.push((s..i + 1, resolve(cs, bs, dir)));
            }
            s = i + 1;
        }
    }
    out
}

pub fn visual_runs(text: &str) -> Vec<(bool, String)> {
    visual_runs_dir(text, Dir::Auto)
}

pub fn visual_runs_dir(text: &str, dir: Dir) -> Vec<(bool, String)> {
    let chars: Vec<char> = text.chars().collect();
    let mut res: Vec<(bool, String)> = Vec::new();
    for (range, r) in resolve_str(text, dir) {
        debug_assert!(range.start <= range.end && range.end <= chars.len());
        debug_assert_eq!(
            r.levels.len(),
            range.len(),
            "one level per character of the range"
        );
        
        let mut prev = r.para_level;
        let lv: Vec<u8> = r
            .levels
            .iter()
            .map(|l| {
                if let Some(l) = l {
                    prev = *l;
                }
                prev
            })
            .collect();
        let mut lv = lv;
        // The paragraph's own characters, taken once: the merge and the run
        // walk both read this slice instead of the whole text by range.
        let Some(seg) = chars.get(range.clone()) else { continue };
        merge_numeric_islands(seg, &mut lv, 0, range.len(), r.para_level);
        
        let mut runs: Vec<(u8, String)> = Vec::new();
        for (&c, &level) in seg.iter().zip(lv.iter()) {
            match runs.last_mut() {
                Some((l, s)) if *l == level => s.push(c),
                _ => runs.push((level, c.to_string())),
            }
        }

fn is_num(c: char) -> bool {
    matches!(c, '0'..='9' | '\u{0660}'..='\u{0669}' | '\u{06F0}'..='\u{06F9}')
}

fn is_num_sep(c: char) -> bool {
    matches!(c, ' ' | '\u{00A0}' | ',' | '.' | ':' | '/' | '-' | '\u{066B}' | '\u{066C}' | '\u{060C}')
}

fn merge_numeric_islands(chars: &[char], lv: &mut [u8], from: usize, to: usize, para: u8) {
    debug_assert!(to <= chars.len() && to <= lv.len(), "merge_numeric_islands: to past an input");
    
    // a number inside a right to left paragraph sits one level above it, and
    // inside a left to right paragraph two levels above it, so the run it forms
    // is lifted out of the surrounding text instead of being folded into it:
    // folding it in leaves the space that separates it from the arabic run on
    // the wrong side, where it is drawn as a gap at the far edge of the line
    // instead of between the number and the word.
    let base = if para & 1 == 1 {
        para.saturating_add(1)
    } else {
        para.saturating_add(2)
    };
    let mut i = from;
    while i < to {
        // the island is the digits and the separators between them. A sign in
        // front of the number is not one of them: it keeps the level the
        // resolver gave it, which is the paragraph's, so it is drawn on the
        // side it was written on instead of being carried to the number's
        // other end with the number's run.
        let Some(&c) = chars.get(i) else { break };
        let start = if is_num(c) {
            i
        } else {
            i += 1;
            continue;
        };
        let mut j = start;
        let mut digits = 0;
        loop {
            match (chars.get(j).copied(), chars.get(j + 1).copied()) {
                (Some(cj), _) if j < to && is_num(cj) => {
                    digits += 1;
                    j += 1;
                }
                (Some(cj), Some(cnext)) if j + 1 < to && is_num_sep(cj) && is_num(cnext) => {
                    j += 1;
                }
                _ => break,
            }
        }
        if digits >= 2
            && let Some(run) = lv.get_mut(start..j) {
                run.fill(base);
            }
        i = j.max(i + 1);
    }
}

        let levels: Vec<Option<u8>> = runs.iter().map(|r| Some(r.0)).collect();
        for i in reorder(&levels) {
            debug_assert!(i < runs.len());
            if let Some((l, s)) = runs.get(i) {
                res.push((l & 1 == 1, s.clone()));
            }
        }
    }
    res
}
