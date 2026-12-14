#!/usr/bin/env python3
"""Check the tree's CABAC initialisation tables against the standard.

Reads the transcript of Rec. ITU-T H.264 (V16) (06/2026) Tables 9-12 to 9-33 in
tests/fixtures/cabac-init/standard.tsv and compares it with
crates/sigha-codecs/src/media/video/h264/cabac_init.rs, entry by entry, in both
directions: every value the standard gives must be the value the tree holds, and
every slot the standard leaves out must hold the tree's "unused" value.

    python3 tools/check-cabac-init.py [--root DIR]

Exit status 0 when the tree matches the standard apart from the divergences
documented in the file under check, 1 otherwise.
"""

import argparse
import pathlib
import re
import sys

# ctxIdx values whose I-slice entry the tree leaves empty on purpose. The reason
# is written at the entry in cabac_init.rs; anything outside this set is a
# difference nobody has agreed to.
DOCUMENTED = {
    ("I", 399): (31, 21),
    ("I", 400): (31, 31),
    ("I", 401): (25, 50),
}

COLUMNS = {"I": 0, "PB0": 1, "PB1": 2, "PB2": 3}
TREE_NAMES = {0: "I", 1: "P/B idc0", 2: "P/B idc1", 3: "P/B idc2"}


def read_standard(path):
    values = {}
    for line in path.read_text().splitlines():
        if not line or line.startswith("#") or line.startswith("ctxIdx"):
            continue
        ctx, column, m, n = line.split("\t")
        values[(column, int(ctx))] = (int(m), int(n))
    return values


def read_tree(path):
    src = path.read_text()

    start = src.index("pub const INIT_I:")
    end = src.index("];", start)
    init_i = [
        None if none else (int(m), int(n))
        for m, n, none in re.findall(
            r"Some\(\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)\)|(None)", src[start:end]
        )
    ]

    start = src.index("= [", src.index("pub const INIT_ALL:"))
    end = src.index("];", start)
    flat = [
        (int(m), int(n))
        for m, n in re.findall(r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", src[start:end])
    ]
    init_all = [flat[k * 1024 : (k + 1) * 1024] for k in range(4)]

    if len(init_i) != 1024 or len(flat) != 4096:
        sys.exit(f"cabac_init.rs does not hold 1024 + 4096 entries: {len(init_i)} + {len(flat)}")
    return init_i, init_all


def main():
    root = pathlib.Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=str(root), help="tree root")
    args = parser.parse_args()
    root = pathlib.Path(args.root)

    standard = read_standard(root / "tests/fixtures/cabac-init/standard.tsv")
    init_i, init_all = read_tree(
        root / "crates/sigha-codecs/src/media/video/h264/cabac_init.rs"
    )

    differences = []
    for (column, ctx), want in sorted(standard.items(), key=lambda kv: (kv[0][1], kv[0][0])):
        have = init_all[COLUMNS[column]][ctx]
        if have != want:
            differences.append((column, ctx, have, want))

    init_i_diffs = []
    for (column, ctx), want in sorted(standard.items(), key=lambda kv: (kv[0][1], kv[0][0])):
        if column == "I" and init_i[ctx] != want:
            init_i_diffs.append((ctx, init_i[ctx], want))

    # The other direction: slots the standard leaves out.
    unspecified_all = []
    for column, index in COLUMNS.items():
        for ctx in range(1024):
            if (column, ctx) not in standard and init_all[index][ctx] != (0, 0):
                unspecified_all.append((column, ctx, init_all[index][ctx]))
    unspecified_i = [
        (ctx, value)
        for ctx, value in enumerate(init_i)
        if value is not None and ("I", ctx) not in standard
    ]

    def known(column, ctx, want):
        return DOCUMENTED.get((column, ctx)) == want

    documented = [d for d in differences if known(d[0], d[1], d[3])]
    unexpected = [d for d in differences if not known(d[0], d[1], d[3])]
    unexpected_i = [d for d in init_i_diffs if not known("I", d[0], d[2])]

    print(f"standard entries: {len(standard)}")
    print(f"INIT_ALL: 4096 slots, INIT_I: 1024 slots ({sum(1 for v in init_i if v)} filled)")
    print(f"differences: {len(differences)} ({len(documented)} documented, {len(unexpected)} not)")
    for column, ctx, have, want in differences:
        print(f"  ctxIdx {ctx:4d}  {column:3s}  tree {have}  standard {want}")
    print(f"INIT_I entries that disagree with the standard: {len(init_i_diffs)}"
          f" ({len(init_i_diffs) - len(unexpected_i)} documented, {len(unexpected_i)} not)")
    for ctx, have, want in init_i_diffs:
        print(f"  ctxIdx {ctx:4d}  INIT_I {have}  standard {want}")
    print(f"INIT_ALL slots the standard leaves out that are not (0, 0): {len(unspecified_all)}")
    for column, ctx, have in unspecified_all:
        print(f"  ctxIdx {ctx:4d}  {column:3s}  tree {have}")
    print(f"INIT_I entries the standard leaves out that are not empty: {len(unspecified_i)}")
    for ctx, have in unspecified_i:
        print(f"  ctxIdx {ctx:4d}  INIT_I {have}")

    if unexpected or unexpected_i or unspecified_all or unspecified_i:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
