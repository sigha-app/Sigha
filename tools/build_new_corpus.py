"""Build the byte+names vocabulary, the mixed corpus, the hash split and the leak check."""
import hashlib, json, re, sys, collections
ROOT='/workspace/rutrix'
LIB=f'{ROOT}/crates/burhan/library.proofs'
BOOKS=f'{ROOT}/crates/rutrix/data/books'
OUT=f'{ROOT}/crates/rutrix/data/new'
import os; os.makedirs(OUT, exist_ok=True)

lines=open(LIB).read().split('\n')
# ---- names: cited entries, tactics, predicates, functions, keywords
cited=set(); tactics=set(); preds=set(); funs=set(); in_steps=False
for l in lines:
    if l.startswith('steps:'): in_steps=True; continue
    if l.startswith('==='): in_steps=False
    if l.startswith('goal:'):
        for m in re.findall(r'\b([A-Z][A-Za-z0-9_]*)\s*\(', l): preds.add(m)
        for m in re.findall(r'\b([a-z][a-z0-9_]{2,})\s*\(', l): funs.add(m)
    if in_steps and l.strip().startswith('cite '): cited.add(l.strip()[5:].split()[0])
    if in_steps and l.startswith('  ') and l.strip():
        w=l.strip().split()[0]
        if re.match(r'^[a-z_]+$', w): tactics.add(w)
names=sorted(cited|tactics|preds|funs)
assert len(names)<=256, f"{len(names)} names do not fit in 256 codes"
code={n:256+i for i,n in enumerate(names)}
print(f"vocab: 256 bytes + {len(names)} names = {256+len(names)} (cited {len(cited)}, tactics {len(tactics)}, predicates {len(preds)}, functions {len(funs)})")

# ---- tokenizer: longest name match first, else the byte
by_len=sorted(names, key=len, reverse=True)
PAT=re.compile('|'.join(re.escape(n) for n in by_len))
def tok_count(text):
    """Tokens = bytes - the characters the names swallow + one token per name."""
    chars=len(text); hits=0; n=0
    for m in PAT.finditer(text):
        n+=1; hits+=len(m.group(0))
    return chars - hits + n

# ---- proof corpus: goal (call) then the tactic lines (result)
entries=[]; cur=None
for l in lines:
    if l.startswith('=== '):
        cur={'name':l[4:].strip(),'goal':None,'steps':[]}; entries.append(cur)
    elif cur is not None:
        if l.startswith('goal:'): cur['goal']=l[6:].strip()
        elif l.startswith('  ') and l.strip(): cur['steps'].append(l.strip())
proof_text=[]
for e in entries:
    if not e['goal'] or not e['steps']: continue
    proof_text.append(f"=== {e['name']}\ngoal: {e['goal']}\n" + '\n'.join('> '+s for s in e['steps']) + "\n<closed>\n")
print("proof entries rendered:", len(proof_text))

# ---- books
books=sorted(os.listdir(BOOKS))
def h(s): return hashlib.sha256(s.encode()).hexdigest()
books_sorted=sorted(books, key=h)
held_books=set(books_sorted[-8:])
train_books=[b for b in books if b not in held_books]
print(f"books: {len(books)} total, {len(held_books)} held out, {len(train_books)} train")

# ---- entries split
ent_sorted=sorted(proof_text, key=lambda t: h(t.split('\n')[0]))
held_entries=ent_sorted[-44:]
train_entries=ent_sorted[:-44]
print(f"entries: {len(proof_text)} total, {len(held_entries)} held out, {len(train_entries)} train")

# ---- tokens
book_tok=sum(tok_count(open(f'{BOOKS}/{b}', errors='ignore').read()) for b in train_books)
proof_tok=sum(tok_count(t) for t in train_entries)
print(f"tokens: books {book_tok:,}  proofs {proof_tok:,}  ratio proofs/books = {proof_tok/book_tok:.4f}")

# ---- the index: proof block repeated 31 times per epoch
repeat=31
total=book_tok+repeat*proof_tok
print(f"one epoch: books once ({book_tok:,}) + proofs x{repeat} ({repeat*proof_tok:,}) = {total:,}; proof share {repeat*proof_tok/total:.4f}")

# ---- leak check: every held-out goal line against every book
def norm(s): return re.sub(r'\s+',' ',s).strip()
book_text=' '.join(norm(open(f'{BOOKS}/{b}', errors='ignore').read()) for b in books)
hits=[]
for t in held_entries:
    goal=[l for l in t.split('\n') if l.startswith('goal:')][0][6:]
    g=norm(goal)
    if len(g)>20 and g in book_text: hits.append(goal[:80])
print(f"leak check: {len(hits)} of {len(held_entries)} held-out goal lines appear verbatim in the books")
for x in hits[:5]: print("  LEAK:", x)

json.dump({'names':len(names),'vocab':256+len(names),'cited':len(cited),'tactics':len(tactics),
 'predicates':len(preds),'functions':len(funs),'proof_entries':len(proof_text),
 'books_train':len(train_books),'books_held':len(held_books),
 'entries_train':len(train_entries),'entries_held':len(held_entries),
 'book_tokens':book_tok,'proof_tokens':proof_tok,'repeat':repeat,'proof_share':repeat*proof_tok/total,
 'leaks':len(hits)}, open(f'{OUT}/build.json','w'), indent=1)
open(f'{OUT}/names.txt','w').write('\n'.join(names)+'\n')

# ---- the tokenized streams, written as u32 little-endian
import struct
def tok_ids(text, pad=512):
    out=[]; pos=0
    for m in PAT.finditer(text):
        out.extend(text[pos:m.start()].encode('utf-8', errors='ignore'))
        out.append(code[m.group(0)]); pos=m.end()
    out.extend(text[pos:].encode('utf-8', errors='ignore'))
    # Name codes are 256 and above by construction; clamping them to a byte was a bug
    # that wrote every name as `?` in the first corpus. The ids are already valid.
    return out
with open(f'{OUT}/books.ids','wb') as f:
    for b in train_books:
        ids=tok_ids(open(f'{BOOKS}/{b}', errors='ignore').read())
        f.write(struct.pack(f'<{len(ids)}I', *ids))
with open(f'{OUT}/proofs.ids','wb') as f:
    for t in train_entries:
        ids=tok_ids(t)
        f.write(struct.pack(f'<{len(ids)}I', *ids))
print("wrote books.ids and proofs.ids")
