import json, os, random, re

# Entries, with the steps block taken verbatim from the library file so a
# multi-line step (a `have` with its sub-proof under it) keeps its nesting.
raw = open('/workspace/sigha/crates/burhan/library.proofs', encoding='utf-8').read().split('\n')
entries = []
cur = None
state = None
for line in raw:
    if line.startswith('=== '):
        if cur:
            entries.append(cur)
        cur = {'name': line[4:].strip(), 'goal': None, 'block': [], 'layer': False, 'steps': 0}
        state = None
        continue
    if cur is None:
        continue
    if line.startswith('state:') and 'steps=' in line:
        cur['steps'] = int(re.search(r'steps=(\d+)', line).group(1))
    if line.startswith('layer: on'):
        cur['layer'] = True
    if state is None:
        if line.startswith('goal:'):
            cur['goal'] = line[len('goal:'):].strip()
        elif line.strip() == 'steps:':
            state = 'steps'
        continue
    if state == 'steps':
        if line.startswith('#'):
            continue
        if line.strip() == '':
            cur['block'].append(line)
            continue
        if not line.startswith(' '):
            state = 'after'
            continue
        cur['block'].append(line)
if cur:
    entries.append(cur)

for e in entries:
    # trailing blank lines are the separator, not part of the block
    while e['block'] and e['block'][-1].strip() == '':
        e['block'].pop()
    e['block_text'] = '\n'.join(e['block']) + '\n'

EXAMPLES = {
    'forall p. forall q. p + q = q + p',
    'exists k. 512 + k = 2401',
    '3*(1*1 + 2*1) = 3*3',
}
pool = [e for e in entries if e['goal'] not in EXAMPLES and not e['layer'] and '\t' not in e['goal']]

rng = random.Random(20261222)
stratum_a = rng.sample(pool, 50)
a_ids = {e['name'] for e in stratum_a}
modal = [e for e in pool if [l.strip() for l in e['block'] if l.strip()] == ['intros', 'identity'] and e['name'] not in a_ids]
stratum_b = rng.sample(modal, 20)

os.makedirs('/workspace/exp/gold', exist_ok=True)
rows = []
for tag, group in (('A', stratum_a), ('B', stratum_b)):
    for e in group:
        rows.append((e['name'], tag, e['goal']))
        open(f"/workspace/exp/gold/{e['name']}.proof", 'w', encoding='utf-8').write(e['block_text'])

with open('/workspace/exp/goals.tsv', 'w', encoding='utf-8') as f:
    f.write('# id\tstratum\tgoal\n')
    for r in rows:
        f.write('\t'.join(r) + '\n')

print('entries', len(entries), 'pool', len(pool), 'A', len(stratum_a), 'B', len(stratum_b))
print('A with multi-line steps', sum(1 for e in stratum_a if len([l for l in e['block'] if l.strip()]) != e['steps']))
print('sample A:', stratum_a[0]['name'], '|', stratum_a[0]['goal'][:60])
print('sample gold block:', repr(stratum_a[0]['block_text'][:120]))
