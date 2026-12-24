# The CABAC initialisation tables of ITU-T H.264, transcribed

`standard.tsv` is the values of variables m and n for the H.264 context-model
initialisation, taken from the standard itself: Rec. ITU-T H.264 (V16)
(06/2026), Tables 9-12 to 9-33, printed pages 231 to 252, published by ITU-T at
`https://www.itu.int/rec/T-REC-H.264-202606-I/en` (the `!!PDF-E` download).

It exists so that the tree's copy of those tables,
`crates/sigha-codecs/src/media/video/h264/cabac_init.rs`, can be checked against
the standard again with one command instead of a re-extraction:

    cargo run -p harness --features checks --bin check_cabac_init

## The file

One line per value the standard specifies, tab separated:

    ctxIdx    column    m    n

`column` is `I` for the tables' "I and SI slices" column, and `PB0`, `PB1`,
`PB2` for the P and B slices columns with `cabac_init_idc` 0, 1 and 2. 4,043
lines: 974 for `I` and 1,023 for each P/B column.

Two kinds of absence, both the standard's and not this file's:

- ctxIdx 276 is in no table. Table 9-21 ends at 275 and Table 9-22 begins at
  277; the standard states the initial state for 276 in a note instead.
- The `I` column has no line for ctxIdx 11 to 53: Tables 9-13 to 9-15 give no
  I-slice row for those contexts, and Table 9-16 prints `na` for 54 to 59.

The file is 56,460 bytes, sha256
`80b320dc91d2ce77fa74c60ec2833637ec96576afaca5d233a6cb46b22c4dfe7`, recorded
here rather than in `gates/fixtures/sources.tsv`: that record is for samples
fetched into `fixtures/`, and its reader rejects a path outside `fixtures/`
(`crates/xtask/src/fixtures.rs`), while these bytes are in git and are a
transcription rather than a sample.

## How it was read

Mechanically, not by eye. `pdftotext -bbox` gives every word with a bounding
box; the ctxIdx of the header row fixes one column per context, the m and n
labels fix the rows, and a value that a narrow cell wraps over two lines (for
example -46 in Table 9-14, printed as -4 above 6) is joined in vertical order.
Afterwards every ctxIdx from 0 to 1023 other than 276 appears exactly once in
each of the four columns, which is the check that the grid was rebuilt whole.

Two things about the source worth keeping:

- Table 9-26 prints ctxIdx **641** between 540 and 542. It is 541 here. The
  rendered page really does print 641; the sequence and the values make the
  intent unambiguous.
- The tables' column order is the standard's, which is not the tree's: the tree
  indexes `INIT_ALL` as `[0]` for intra and `[1..4]` for `cabac_init_idc`, and
  `column` above names the same four columns by their spec heading.

## What agrees with it

Independently of the PDF, the same 4,043 values agree with ffmpeg's
`cabac_context_init_I[1024][2]` and `cabac_context_init_PB[3][1024][2]` in
`libavcodec/h264_cabac.c` (master), which is a second transcription made from
the standard by other hands. That is corroboration, not proof: ffmpeg's zeros
double as "unused" markers, so the agreement covers the values the standard
gives and says nothing about the slots it leaves out.
