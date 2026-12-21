# The corpora

`corpus.txt` and `corpus-big.txt` are **not in the repository**: they are downloaded,
because they are tens of megabytes of somebody else's text and a git history is the wrong
place for them.

## What they are

Both are assembled from **Project Gutenberg** ebooks. Project Gutenberg's texts are in the
**public domain in the United States** - that is what Gutenberg says of the editions it
distributes, and its terms are at <https://www.gutenberg.org/policy/permission.html>.
Each file here is one ebook with its own header and footer removed, and the files are
concatenated in id order.

This page records what the source says and where it says it. **It is not legal advice.**
Whether a text is free to use where you are is a question for someone qualified to answer
it, not a sentence in a README.

| file | books | bytes | what it is |
| --- | --- | --- | --- |
| `corpus.txt` | 1 | 5,422,621 | the complete works of Shakespeare, ebook 100 |
| `corpus-big.txt` | 86 | 54,893,549 | every other book in `books.sha256` |

The 87 books are 60,778,375 bytes before each one's Gutenberg header and footer come off.

## How to rebuild them

```
./download.sh          # fetches the books into data/books/ and rebuilds both corpora
```

Every book is pinned in `books.sha256` by id, byte count, sha256 and the one URL it comes
from, and `download.sh` refuses a file that does not match its row: a corpus that silently
lost a book is a corpus whose loss no number shows. The script also checks the two corpus
sizes against the numbers in this table, so a change to the stripping is a change someone
has to write down.

Eleven of the ids have no `/files/<id>/<id>-0.txt` any more and come from the epub cache
path; the manifest names the URL each one actually came from, which is why the URLs are in
it and not in the script.

The list of ids is in `books.sha256`. Nothing here is scraped from a site that does not
say what its licence is: every id is a Project Gutenberg ebook id, and the licence is
Gutenberg's, which is stated on every one of their pages.
