import collections

goals = {}
for l in open('/workspace/exp/goals.tsv').read().split('\n'):
    if not l or l.startswith('#'):
        continue
    f = l.split('\t')
    goals[f[0]] = (f[1], f[2])

solved = []
for l in open('/workspace/exp/res_v2.tsv'):
    f = l.rstrip('\n').split('\t')
    if f[2] == '1':
        solved.append(f[1])

with open('/workspace/exp/goals_solved.tsv', 'w') as fh:
    fh.write('# id\tstratum\tgoal  (the goals the base model already closes)\n')
    for gid in solved:
        s, g = goals[gid]
        fh.write(f'{gid}\t{s}\t{g}\n')

specs = ['base\tbase\t0\t0']
for i in range(24):
    specs.append(f'layer{i}\tlayer\t{i}\t0')
for i in range(24):
    specs.append(f'attn{i}\tattn\t{i}\t0')
for i in range(24):
    specs.append(f'mlp{i}\tmlp\t{i}\t0')
open('/workspace/exp/specs_layer.tsv', 'w').write('\n'.join(specs) + '\n')

specs = []
for l in range(24):
    for h in range(14):
        specs.append(f'head{l}_{h}\thead\t{l}\t{h}')
open('/workspace/exp/specs_head.tsv', 'w').write('\n'.join(specs) + '\n')

print('solved goals', len(solved), collections.Counter(goals[g][0] for g in solved))
print('layer specs', 73, 'head specs', len(specs))
