import collections, statistics

rows = collections.defaultdict(list)
for l in open('/workspace/exp/res_nll_head.tsv'):
    f = l.rstrip('\n').split('\t')
    rows[f[0]].append(float(f[2]))
full = {k: statistics.mean(v) for k, v in rows.items() if len(v) == 20}
BASE = 0.6382
d = {k: v - BASE for k, v in full.items()}

pos = sorted(((k, v) for k, v in d.items() if v > 0), key=lambda x: -x[1])
tot = sum(v for _, v in pos)
cum = 0
top = []
for k, v in pos:
    cum += v
    top.append(k)
    if cum >= 0.9 * tot:
        break

neg = [k for k, v in d.items() if v < 0]

def write(path, keys):
    with open(path, 'w') as f:
        for k in sorted(keys):
            l, h = k[4:].split('_')
            f.write(f'{l} {h}\n')

write('/workspace/exp/mask_neg136.txt', neg)
write('/workspace/exp/mask_drop219.txt', [k for k in d if k not in set(top)])

print('top117 count', len(top), 'neg', len(neg), 'drop219', 336 - len(top))
per = collections.Counter(int(k[4:].split('_')[0]) for k in top)
print('kept heads per layer (top117):', [(l, per[l]) for l in range(24)])
perneg = collections.Counter(int(k[4:].split('_')[0]) for k in neg)
print('neg heads per layer:', [(l, perneg[l]) for l in range(24)])
print('layers with zero kept heads:', [l for l in range(24) if per[l] == 0])
