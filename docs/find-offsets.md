# Offsets from `find`, and the two ways they go wrong

`str::find` and `str::rfind` return a **byte** offset. `Vec<char>` is indexed by a **char**
index, and a `&str` can only be sliced at a char boundary. So there are two mistakes available
every time an offset comes back from `find`:

1. **a byte offset used as a char index** - it does not panic, it reads the wrong element, and a
   function that returns "nothing found" looks exactly like a function that found nothing;
2. **a byte offset used to slice a `&str` off a boundary** - that one panics, or splits a
   character in half.

The first is the worse of the two. A panic is a report. A silent wrong answer is not.

## The one that was here

`crates/burhan/examples/library.rs`, in the generator of `docs/burhan-library.md`:

```rust
let Some(pos) = text.find("pub fn derived()") else { return out };   // byte offset
let chars: Vec<char> = text.chars().collect();                        // char vector
while i < chars.len() && chars[i] != '{' { i += 1; }                  // indexed with it
```

Measured at `b20afc16`, the tree this audit was run on: `eisenstein.rs` has non-ASCII bytes in a
comment before its `derived()` list, so the byte offset
and the char index disagreed, the scan started past the list, and `registered_in` returned an
**empty list without an error**. `eisenstein` - 79 theorems - was simply not in the registered
set, and 62 rows of the page came out with no dependencies in the generator's output. The page
was right; the port was silently empty.

Found by comparing the generator's 278 rows against the page's, row by row: 62 rows disagreed and
all 62 were in `eisenstein`. Fixed in `05e2ab52` by searching in the char vector, so both sides
of the index are char indices. After the fix: 278 rows, 0 mismatches, field by field.

**That is what shape 1 looks like from the outside: not a crash, a hole.**

## The audit

Every `.find(`, `.rfind(` and `.position(` in `crates/` at `b20afc16`, then every site where the
offset it returns is used as an index or inside a slice:

```
rg -n '\.find\(|\.position\(|\.rfind\(' --glob '*.rs' | wc -l     -> 710 sites in 189 files
```

Of those, 54 sites use the offset as an index or in a slice within the same function, and each
one is classified below. **One of them was wrong: the generator above, now fixed.** The other 53
hold, and they hold for one of four reasons:

- **A**: the offset `find` returned is a char boundary of that string, so `&s[..i]` and `&s[i..]`
  cannot split a character.
- **B**: the offset is `find` plus the length of an **ASCII** pattern, which lands on a boundary
  again (`find('"') + 1`, `find("-->") + 3`, `find("/Encoding") + 9`).
- **C**: the receiver is `&[u8]`, not `str`, so there is no boundary to split. The binary parsers
  are all in this group.
- **D**: an index into a `Vec` (a `position` over a slice of structs), not an offset into a
  string at all.

Nothing was changed that was not measured: the 53 that hold are recorded, not edited.

## The table

| file | line | kind | verdict | why |
| --- | --- | --- | --- | --- |
| `crates/burhan/examples/library.rs` | 354 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/burhan/src/artifact.rs` | 1738 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/burhan/src/artifact.rs` | 1741 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/burhan/src/artifact.rs` | 1742 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/burhan/src/artifact.rs` | 2209 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/burhan/src/catalogue.rs` | 262 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/burhan/src/kernel.rs` | 1969 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/burhan/src/kernel.rs` | 2479 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/burhan/src/kernel.rs` | 2496 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/burhan/src/recorder.rs` | 236 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/burhan/src/source.rs` | 272 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/lawha/src/fileicon.rs` | 210 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/lawha/src/fileicon.rs` | 221 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/lawha/src/tree.rs` | 1411 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/sigha-codecs/src/enc/h264/quant.rs` | 9 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/sigha-codecs/src/enc/mkv_write.rs` | 347 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/sigha-codecs/src/media/audio/ogg.rs` | 82 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/sigha-codecs/src/media/audio/track.rs` | 131 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/sigha-codecs/src/media/container/mkv.rs` | 296 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/sigha-codecs/src/media/image/jpeg/coeff.rs` | 384 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/sigha-codecs/src/media/video/h264/p_slice.rs` | 895 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/sigha-codecs/src/media/video/mpeg4.rs` | 21 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/sigha-codecs/src/media/video/sequence.rs` | 107 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/sigha-draw/src/draw/dxf.rs` | 82 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/sigha-formats/src/edit/docx.rs` | 597 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/sigha-formats/src/edit/docx.rs` | 599 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/sigha-formats/src/elf.rs` | 309 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/sigha-formats/src/elf.rs` | 576 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/sigha-formats/src/pdf_text.rs` | 605 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/sigha-formats/src/pdf_text.rs` | 607 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/sigha-formats/src/pdf_text.rs` | 612 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/sigha-formats/src/pe.rs` | 415 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/sigha-formats/src/pe.rs` | 501 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/sigha-formats/src/xml.rs` | 124 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/sigha-formats/src/xml.rs` | 202 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/sigha-formats/src/xml.rs` | 205 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/sigha-formats/src/xml.rs` | 218 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/sigha-formats/src/xml.rs` | 225 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/sigha-formats/src/xml.rs` | 243 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/sigha-formats/src/xml.rs` | 291 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/sigha-scene/src/mesh/ply.rs` | 104 | 2 | holds | the receiver is `&[u8]`, so there is no char boundary to split |
| `crates/xtask/src/claims.rs` | 1634 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/xtask/src/contracts.rs` | 508 | - | holds | an index into a `Vec`, not an offset into a `str` |
| `crates/xtask/src/graph.rs` | 2066 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/xtask/src/graph.rs` | 2082 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/xtask/src/map.rs` | 482 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/xtask/src/map.rs` | 650 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/xtask/src/matrix.rs` | 1387 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/xtask/src/matrix.rs` | 1532 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/xtask/src/matrix.rs` | 1801 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |
| `crates/xtask/src/matrix.rs` | 1834 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/xtask/src/mutate.rs` | 439 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/xtask/src/ra_diagnostics.rs` | 44 | 2 | holds | the offset `find` returned is a char boundary of that string, so the slice cannot split a char |
| `crates/xtask/src/ra_diagnostics.rs` | 49 | 2 | holds | the offset is `find` + the length of an ASCII pattern, which lands on a boundary again |

## The other way in: a number that never came from `find`

An offset is not the only way to index a char vector with a byte quantity. `s.len()` is bytes,
and a byte count used on a `Vec<char>` is the same mistake as shape 1 - it just does not start at
`find`. So the question is narrower than "every `len` in the tree": **where is a `Vec<char>`
built at all, and what indexes it?**

```
rg -n 'Vec<char>|chars\(\)\.collect' --glob '*.rs'    -> 38 declarations in 16 files
```

29 of those 38 index the vector. Every one of the 29 indices is a **char** index: it comes from
`char_indices()`, from a scan over the char vector itself, or from a terminal column. None of
them is a byte length or a byte offset. So `find` was not the only possible source of the bug,
but it was the only one that had it.

| file | the char vector | the index expression, escaped for the table |
| --- | --- | --- |
| `crates/sigha-formats/src/pdf_text.rs` | `chars` | `tail = chars.get(cut..).unwrap_or(&[]).iter().collect();` |
| `crates/sigha-formats/src/pdf_text.rs` | `chars` | `let c = chars.get(i).copied().unwrap_or(' ');` |
| `crates/lawha/src/term_view.rs` | `shaped` | `let mut ch = shaped.get(col).copied().unwrap_or(cell.ch);` |
| `crates/lawha/src/term_view.rs` | `shaped` | `let ch = shaped.get(c).copied().unwrap_or(cell.ch);` |
| `crates/sigha-codecs/src/ocr/tok.rs` | `ch` | `out.push(ch[i..end].iter().collect());` |
| `crates/sigha-codecs/src/ocr/ocr.rs` | `cs` | `let tail = &cs[l - win_chars..];` |
| `crates/sigha-text/src/cluster.rs` | `chars` | `let (Some(&prev), Some(&here)) = (chars.get(char_off - 1), chars.get(char_off)) else {` |
| `crates/sigha-text/src/bidi.rs` | `chars` | `let Some(seg) = chars.get(range.clone()) else { continue };` |
| `crates/sigha-text/src/bidi.rs` | `chars` | `let Some(seg) = chars.get(range.clone()) else { continue };` |
| `crates/burhan/src/chain.rs` | `b` | `let c = b[i];` |
| `crates/burhan/examples/library.rs` | `b` | `if b[i] == '/' && i + 1 < n && b[i + 1] == '/' {` |
| `crates/burhan/examples/library.rs` | `bytes` | `if bytes[i] == '\n' { line += 1; i += 1; continue; }` |
| `crates/burhan/examples/library.rs` | `chars` | `if is_ident(chars[i]) && (i == 0 \|\| !is_ident(chars[i - 1])) {` |
| `crates/burhan/examples/library.rs` | `chars` | `if chars[s..s + pat.len()] == pat[..] { pos = Some(s); break; }` |
| `crates/burhan/examples/library.rs` | `pat` | `if chars[s..s + pat.len()] == pat[..] { pos = Some(s); break; }` |
| `crates/xtask/src/prove.rs` | `b` | `if b[i].is_ascii_digit() {` |
| `crates/xtask/src/json.rs` | `b` | `fn ws(b: &[char], i: &mut usize) { while *i < b.len() && matches!(b[*i], ' ' \| '\t' \| ` |
| `crates/xtask/src/laws.rs` | `b` | `let c = b[i];` |
| `crates/xtask/src/laws.rs` | `b` | `let c = b[i];` |
| `crates/xtask/src/laws.rs` | `chars` | `while start > 0 && (chars[start - 1].is_alphanumeric() \|\| chars[start - 1] == '_') {` |
| `crates/xtask/src/laws.rs` | `bytes` | `let c = bytes[i];` |
| `crates/xtask/src/laws.rs` | `bytes` | `let boundary = bytes.get(i).map(\|c\| !(c.is_ascii_alphanumeric() \|\| *c == '_')).unwra` |
| `crates/xtask/src/laws.rs` | `code` | `if code[i..i + nd.len()] != nd[..] {` |
| `crates/xtask/src/laws.rs` | `orig` | `while j < orig.len() && (orig[j] == ' ' \|\| orig[j] == '\n') {` |
| `crates/xtask/src/laws.rs` | `nd` | `if code[i..i + nd.len()] != nd[..] {` |
| `crates/xtask/src/laws.rs` | `code` | `if code[i..i + needle.len()] == needle[..] {` |
| `crates/xtask/src/laws.rs` | `orig` | `while j < orig.len() && orig[j] != '"' {` |
| `crates/xtask/src/laws.rs` | `needle` | `if code[i..i + needle.len()] == needle[..] {` |
| `crates/sigha-net/src/punycode.rs` | `digits` | `let Some(&c) = digits.get(at) else {` |

Two of the 29 read a vector they did not build themselves, and those are the ones to check
first: `pdf_text.rs:1900` slices at `cut`, which is `chars.iter().rposition(..) + 1` on that
same vector, and `cluster.rs:88` slices at `char_off - 1` and `char_off`, a char offset by name
and by construction.

## The rule

An offset from `find` is a **byte** offset. If it indexes a `Vec<char>`, the code is wrong and
will not say so. If it slices a `&str` at `find(...) + k`, `k` has to be the length of an ASCII
pattern or the slice can land inside a character.

The check that catches shape 1 is not a compiler warning: it is a comparison against a source
that was produced another way. That is how this one was found at `b20afc16` - 62 rows of
disagreement, all in one module, from a function that returned an empty list and no error.
