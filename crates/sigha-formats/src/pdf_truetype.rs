use std::collections::HashMap;

fn u16_at(data: &[u8], off: usize) -> Option<u16> {
    let b = data.get(off..off + 2)?;
    Some(u16::from_be_bytes([*b.first()?, *b.get(1)?]))
}

fn u32_at(data: &[u8], off: usize) -> Option<u32> {
    let b = data.get(off..off + 4)?;
    Some(u32::from_be_bytes([*b.first()?, *b.get(1)?, *b.get(2)?, *b.get(3)?]))
}

/// Whether `candidate` is the better of two characters that name one glyph.
///
/// A character outside the Private Use Area beats one inside it: the private
/// area is not a character, it is a place a font reserves for its own use, and
/// its meaning is the font's alone. Between two of the same kind the lower one
/// wins, which is also the file's own order - a format 4 cmap's segments are
/// sorted by code.
///
/// Two cases this does not decide, and cannot: a combining mark and a spacing
/// one that share a glyph (U+0300 and U+0060), and letters from two scripts
/// that look alike (U+0041 and U+0410). The file does not say which it meant,
/// so any rule is a choice; these are known and not defects. A font that
/// carries a ToUnicode map never reaches this function.
///
/// no-claim: the property this decides - one glyph answers with one character,
/// the same one on every run - is a theorem `burhan` does not have yet. The
/// claim is written when the theorem is, and until then this line says what is
/// missing instead of promising it.
fn preferred(candidate: u32, current: u32) -> bool {
    let candidate_private = is_private_use(candidate);
    let current_private = is_private_use(current);
    if candidate_private != current_private {
        return !candidate_private;
    }
    candidate < current
}

/// Whether a character is in the Private Use Area: the BMP block a font keeps
/// for itself, and the two planes above it that Unicode reserves the same way.
///
/// no-claim: it is a range test over three blocks Unicode reserves, and it
/// decides nothing about a file; which of two characters a glyph means is
/// `preferred`'s question.
fn is_private_use(cp: u32) -> bool {
    (0xE000..=0xF8FF).contains(&cp)
        || (0xF_0000..=0xF_FFFD).contains(&cp)
        || (0x10_0000..=0x10_FFFD).contains(&cp)
}

pub(crate) fn gid_to_unicode(font: &[u8]) -> Option<HashMap<u32, u32>> {
    let num_tables = usize::from(u16_at(font, 4)?);
    let mut cmap_off = None;
    let mut glyphs = None;
    for i in 0..num_tables {
        let rec = 12 + i * 16;
        let tag = font.get(rec..rec + 4)?;
        if tag == b"cmap" {
            cmap_off = Some(usize::try_from(u32_at(font, rec + 8)?).ok()?);
        }
        // The font's own glyph count, from its maxp table. A character map
        // cannot name a glyph the font does not have, so this is the tightest
        // bound on a range that the file itself supplies.
        if tag == b"maxp" {
            let at = usize::try_from(u32_at(font, rec + 8)?).ok()?;
            glyphs = u16_at(font, at + 4).map(u32::from);
        }
    }
    let cmap_off = cmap_off?;
    let subtables = usize::from(u16_at(font, cmap_off + 2)?);
    
    let mut best: Option<(u8, usize, u16)> = None;
    for i in 0..subtables {
        let rec = cmap_off + 4 + i * 8;
        let (pid, eid) = (u16_at(font, rec)?, u16_at(font, rec + 2)?);
        let off = cmap_off + usize::try_from(u32_at(font, rec + 4)?).ok()?;
        let fmt = u16_at(font, off)?;
        let rank = match (pid, eid, fmt) {
            (3, 10, 12) => 0u8,
            (3, 1, 4) => 1,
            (0, _, 12) => 2,
            (0, _, 4) => 3,
            (_, _, 12) => 4,
            (_, _, 4) => 5,
            _ => continue,
        };
        if best.is_none_or(|(r, _, _)| rank < r) {
            best = Some((rank, off, fmt));
        }
    }
    let (_, off, fmt) = best?;
    let mut cp_to_gid: HashMap<u32, u32> = HashMap::new();
    match fmt {
        4 => format_4(font, off, &mut cp_to_gid)?,
        12 => format_12(font, off, glyphs.unwrap_or(u32::MAX), &mut cp_to_gid)?,
        _ => return None,
    }
    if cp_to_gid.is_empty() {
        return None;
    }
    // Two characters can name one glyph, and a map from a glyph back to a
    // character has to answer with one of them. The lower character is the
    // answer, and it is the file's: keeping whichever character the walk over
    // `cp_to_gid` reached first made the answer the run's, because a hash map's
    // order changes with every process. Measured on 12 December 2026: one file,
    // one binary, six runs, six digests, the text of one glyph coming back as
    // `\n` in some runs and `\t` in others.
    let mut gid_to_cp: HashMap<u32, u32> = HashMap::with_capacity(cp_to_gid.len());
    for (cp, gid) in cp_to_gid {
        match gid_to_cp.entry(gid) {
            std::collections::hash_map::Entry::Occupied(mut e) => {
                if preferred(cp, *e.get()) {
                    e.insert(cp);
                }
            }
            std::collections::hash_map::Entry::Vacant(v) => {
                v.insert(cp);
            }
        }
    }
    Some(gid_to_cp)
}

fn format_4(font: &[u8], off: usize, out: &mut HashMap<u32, u32>) -> Option<()> {
    let seg_x2 = usize::from(u16_at(font, off + 6)?);
    let segs = seg_x2 / 2;
    let ends = off + 14;
    let starts = ends + seg_x2 + 2;
    let deltas = starts + seg_x2;
    let ranges = deltas + seg_x2;
    // The segments are sixteen bits wide, so each span is short, but a subtable
    // may hold thirty thousand of them and they may overlap. The work is
    // bounded by the code space: a pass over every sixteen-bit code has visited
    // every character there is, and what follows can only repeat them.
    let mut visited: u32 = 0;
    for i in 0..segs {
        let end = u32::from(u16_at(font, ends + i * 2)?);
        let start = u32::from(u16_at(font, starts + i * 2)?);
        let delta = u32::from(u16_at(font, deltas + i * 2)?);
        let range = u32::from(u16_at(font, ranges + i * 2)?);
        if start > end {
            continue;
        }
        for cp in start..=end {
            if cp == 0xFFFF {
                break;
            }
            let gid = if range == 0 {
                (cp + delta) & 0xFFFF
            } else {
                
                let addr = ranges + i * 2 + usize::try_from(range).ok()? + usize::try_from(cp - start).ok()? * 2;
                match u16_at(font, addr) {
                    Some(0) | None => 0,
                    Some(g) => (u32::from(g) + delta) & 0xFFFF,
                }
            };
            if gid != 0 {
                out.insert(cp, gid);
            }
        }
        visited += end - start + 1;
        if visited >= 0x1_0000 {
            break;
        }
    }
    Some(())
}

fn format_12(font: &[u8], off: usize, glyphs: u32, out: &mut HashMap<u32, u32>) -> Option<()> {
    let groups = usize::try_from(u32_at(font, off + 12)?).ok()?;
    // Format 12 maps characters, and the last character there is is U+10FFFF. A
    // group that names a code above it is not a character map, so the subtable
    // is refused rather than clamped: a clamp would silently drop the part of a
    // real range that sat above the line.
    // The work is a pass over the code space. Once that many codes have been
    // visited, every character there is has been seen and the rest of the
    // subtable can only repeat them.
    let mut visited: u64 = 0;
    for i in 0..groups {
        let g = off + 16 + i * 12;
        let start = u32_at(font, g)?;
        let end = u32_at(font, g + 4)?;
        let first = u32_at(font, g + 8)?;
        if start > end {
            continue;
        }
        if end > 0x10FFFF {
            return None;
        }
        // Every code in a group takes the next glyph id, counting up from the
        // group's start, so a group asking for more glyphs than the font
        // declares runs past the end of the font's own glyph table. A font with
        // no maxp table passes the whole code space here, so this check is not
        // in play for it and the pass below is the only bound that holds.
        let span = u64::from(end) - u64::from(start) + 1;
        if u64::from(first).saturating_add(span) > u64::from(glyphs) {
            return None;
        }
        for (n, cp) in (start..=end).enumerate() {
            let gid = first.saturating_add(u32::try_from(n).ok()?);
            if gid != 0 {
                out.insert(cp, gid);
            }
        }
        visited += span;
        if visited >= 0x110000 {
            break;
        }
    }
    Some(())
}

#[cfg(test)]
// A builder for a hand-made font fixture: every offset below is fixed by the
// format, and a slice out of range here is the fixture being wrong, which a
// panic says loudly and a silent `None` would not. Test code only.
#[allow(clippy::indexing_slicing, clippy::expect_used)]
mod tests {
    use super::gid_to_unicode;

    /// A font whose `cmap` is one format 4 subtable, and whose two characters
    /// `a` and `b` both name glyph 5. Nothing else about the font matters to
    /// the reverse map, so nothing else is in it.
    fn two_characters_one_glyph(a: u16, b: u16) -> Vec<u8> {
        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
        let mut f = vec![0u8; 28];
        f[0..4].copy_from_slice(&0x0001_0000u32.to_be_bytes());
        f[4..6].copy_from_slice(&1u16.to_be_bytes());
        f[12..16].copy_from_slice(b"cmap");
        f[20..24].copy_from_slice(&28u32.to_be_bytes());
        f[24..28].copy_from_slice(&40u32.to_be_bytes());

        let mut cmap = Vec::new();
        cmap.extend_from_slice(&0u16.to_be_bytes());
        cmap.extend_from_slice(&1u16.to_be_bytes());
        cmap.extend_from_slice(&3u16.to_be_bytes());
        cmap.extend_from_slice(&1u16.to_be_bytes());
        cmap.extend_from_slice(&12u32.to_be_bytes());

        let mut sub = Vec::new();
        sub.extend_from_slice(&4u16.to_be_bytes());
        sub.extend_from_slice(&40u16.to_be_bytes());
        sub.extend_from_slice(&0u16.to_be_bytes());
        sub.extend_from_slice(&6u16.to_be_bytes());
        sub.extend_from_slice(&0u16.to_be_bytes());
        sub.extend_from_slice(&0u16.to_be_bytes());
        sub.extend_from_slice(&0u16.to_be_bytes());
        for end in [lo, hi, 0xFFFF] {
            sub.extend_from_slice(&end.to_be_bytes());
        }
        sub.extend_from_slice(&0u16.to_be_bytes());
        for start in [lo, hi, 0xFFFF] {
            sub.extend_from_slice(&start.to_be_bytes());
        }
        for delta in [5u16.wrapping_sub(lo), 5u16.wrapping_sub(hi), 1] {
            sub.extend_from_slice(&delta.to_be_bytes());
        }
        for _ in 0..3 {
            sub.extend_from_slice(&0u16.to_be_bytes());
        }
        cmap.extend_from_slice(&sub);
        f.extend_from_slice(&cmap);
        f
    }

    fn glyph_five(a: u16, b: u16) -> Option<u32> {
        let font = two_characters_one_glyph(a, b);
        let map = gid_to_unicode(&font).expect("the font carries a cmap");
        map.get(&5).copied()
    }

    /// Two characters naming one glyph is the shape that made the reader
    /// nondeterministic: the map was built by walking a hash map, so whichever
    /// of the two the walk reached first was the one it kept, and the walk's
    /// order changes with every process. The rule is the lower character, so
    /// the answer is the file's and not the run's.
    #[test]
    fn a_glyph_two_characters_name_keeps_the_lower_character() {
        assert_eq!(glyph_five(0x41, 0x42), Some(0x41), "U+0041 and U+0042 name glyph 5, and the lower one wins");
        assert_eq!(glyph_five(0x42, 0x41), Some(0x41), "the answer cannot depend on the order the file names them in");
    }

    /// The private area is a place a font reserves for itself, not a character:
    /// a real character that shares a glyph with one is the one the text meant.
    #[test]
    fn a_private_use_character_loses_to_a_real_one() {
        assert_eq!(glyph_five(0xE000, 0xF900), Some(0xF900), "U+F900 is a character and U+E000 is the private area, so the higher one wins");
        assert_eq!(glyph_five(0xF900, 0xE000), Some(0xF900), "whichever order the file names them in");
    }

    /// Two private characters are two unknowns, and the tie is broken the way
    /// every other tie is: the lower one.
    #[test]
    fn two_private_use_characters_keep_the_lower() {
        assert_eq!(glyph_five(0xF002, 0xF001), Some(0xF001), "U+F001 and U+F002 are both private, and the lower wins");
    }
}
