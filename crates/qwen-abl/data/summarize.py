import collections, sys

goals = {}
for l in open('/workspace/exp/goals.tsv').read().split('\n'):
    if not l or l.startswith('#'):
        continue
    f = l.split('\t')
    goals[f[0]] = f[1]

for path in sys.argv[1:]:
    rows = [l.rstrip('\n').split('\t') for l in open(path)]
    print('==', path, 'n =', len(rows))
    agg = collections.defaultdict(collections.Counter)
    for r in rows:
        s = goals[r[1]]
        agg[s]['n'] += 1
        agg[s]['acc'] += int(r[2])
        agg[s]['first'] += int(r[4])
        agg[s]['v:' + (r[3] or 'accepted')] += 1
    for s in sorted(agg):
        c = agg[s]
        print(f'  stratum {s}: n={c["n"]} accepted={c["acc"]} first_step_applies={c["first"]}  verdicts={ {k[2:]: v for k, v in c.items() if k.startswith("v:")} }')
    tot_acc = sum(int(r[2]) for r in rows)
    tot_first = sum(int(r[4]) for r in rows)
    print(f'  total: accepted {tot_acc}/{len(rows)} = {100*tot_acc/len(rows):.1f}%, first_step_applies {tot_first}/{len(rows)}')
    # what the model emitted, most common first step
    firsts = collections.Counter(r[6].split(' ; ')[0] if r[6] else '(empty)' for r in rows)
    print('  most common first step:', firsts.most_common(6))
    lens = collections.Counter(int(r[5]) for r in rows)
    print('  decode length (tokens): min', min(lens), 'max', max(lens))
