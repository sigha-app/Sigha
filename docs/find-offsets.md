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

`eisenstein.rs` has non-ASCII bytes in a comment before its `derived()` list, so the byte offset
and the char index disagreed, the scan started past the list, and `registered_in` returned an
**empty list without an error**. `eisenstein` - 79 theorems - was simply not in the registered
set, and 62 rows of the page came out with no dependencies in the generator's output. The page
was right; the port was silently empty.

Found by comparing the generator's 278 rows against the page's, row by row: 62 rows disagreed and
all 62 were in `eisenstein`. Fixed in `ab59266a` by searching in the char vector, so both sides
of the index are char indices. After the fix: 278 rows, 0 mismatches, field by field.

**That is what shape 1 looks like from the outside: not a crash, a hole.**

## The audit

Every `.find(`, `.rfind(` and `.position(` in `crates/` at `2e058887`, then every site where the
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

## The rule

An offset from `find` is a **byte** offset. If it indexes a `Vec<char>`, the code is wrong and
will not say so. If it slices a `&str` at `find(...) + k`, `k` has to be the length of an ASCII
pattern or the slice can land inside a character.

The check that catches shape 1 is not a compiler warning: it is a comparison against a source
that was produced another way. That is how this one was found - 62 rows of disagreement, all in
one module, from a function that returned an empty list and no error.
