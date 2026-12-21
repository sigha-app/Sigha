#!/bin/sh
# Rebuild data/corpus.txt and data/corpus-big.txt from Project Gutenberg.
#
# The texts are public domain in the United States and are distributed by Project
# Gutenberg under its own terms (https://www.gutenberg.org/policy/permission.html).
# Nothing here is committed: a corpus is downloaded, not versioned.
#
# Every book is pinned in `data/books.sha256` by id, byte count, sha256 and the one URL
# it comes from. The pin is the point: an earlier version of this script fetched
# `/files/<id>/<id>-0.txt` for every id and wrote `|| true` after the fetch, so the
# eleven ids whose file lives at the epub cache path went missing without a word and
# the corpus was 75 books where it said 87. A download that does not match its row is
# refused here, and nothing is written.
set -eu
cd "$(dirname "$0")"

MANIFEST=data/books.sha256
mkdir -p data/books

while IFS='	' read -r id bytes sha url; do
  case "$id" in ''|\#*) continue ;; esac
  file="data/books/$id.txt"
  if [ -s "$file" ] && [ "$(sha256sum "$file" | cut -d' ' -f1)" = "$sha" ]; then
    continue
  fi
  rm -f "$file"
  if ! curl -sSfL --max-time 120 -o "$file" "$url"; then
    echo "download.sh: $id could not be fetched from $url" >&2
    rm -f "$file"
    exit 1
  fi
  got_bytes=$(wc -c < "$file" | tr -d ' ')
  got_sha=$(sha256sum "$file" | cut -d' ' -f1)
  if [ "$got_bytes" != "$bytes" ] || [ "$got_sha" != "$sha" ]; then
    echo "download.sh: $id does not match data/books.sha256" >&2
    echo "download.sh:   expected $bytes bytes, sha256 $sha" >&2
    echo "download.sh:   got      $got_bytes bytes, sha256 $got_sha" >&2
    echo "download.sh: the file changed, or the URL serves another edition; nothing was built" >&2
    rm -f "$file"
    exit 1
  fi
  echo "download.sh: $id $bytes bytes"
done < "$MANIFEST"

python3 - <<'PY'
import glob, os, re, sys

# The two sizes this build has to produce. They are a function of the pinned books and
# of `strip` below, so a change to either is a change to the corpus and has to be said
# here rather than discovered by a training run on different text.
EXPECTED = {"corpus.txt": 5422621, "corpus-big.txt": 54893549}

def strip(raw):
    m = re.search(r'\*\*\* ?START OF (THE|THIS) PROJECT GUTENBERG EBOOK.*?\*\*\*', raw, re.S)
    if m: raw = raw[m.end():]
    m = re.search(r'\*\*\* ?END OF (THE|THIS) PROJECT GUTENBERG EBOOK', raw)
    if m: raw = raw[:m.start()]
    return raw.strip() + '\n\n'

books = {p: strip(open(p, 'rb').read().decode('utf-8', 'ignore')) for p in sorted(glob.glob('data/books/*.txt'))}
open('data/corpus.txt', 'w').write(books['data/books/100.txt'])
big = [t for p, t in books.items() if p != 'data/books/100.txt']
open('data/corpus-big.txt', 'w').write('\n\n'.join(big))

# Measured on the files that were written, not on the pieces: the join adds two bytes
# per book and a sum over the pieces is not the size of the corpus.
sizes = {name: os.path.getsize(f"data/{name}") for name in EXPECTED}
bad = {name: (sizes[name], want) for name, want in EXPECTED.items() if sizes[name] != want}
for name, (got, want) in bad.items():
    print(f"download.sh: {name} is {got} bytes and this build expects {want}", file=sys.stderr)
if bad:
    print("download.sh: the books are pinned, so a different size is a different strip or a different set", file=sys.stderr)
    sys.exit(1)
print(f"corpus.txt {sizes['corpus.txt']} bytes; corpus-big.txt {sizes['corpus-big.txt']} bytes from {len(big)} books")
PY
