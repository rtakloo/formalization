"""Check environment coverage and render dependencies from Lean, including through private helpers."""
from pathlib import Path
import sys, re
base = Path(__file__).resolve().parents[1]
src=Path(sys.argv[1])
out=Path(sys.argv[2])
out.mkdir(exist_ok=True)
index=(base/'Theorems.tsv').read_text().splitlines()[1:]
names=[s.split('\t')[2] for s in index]
graph,proofs={},set()
summary=[]
for row in src.read_text().splitlines():
    kind,name,values=row.split('\t')
    if kind=='audit':
        summary.append((int(name),set(values[2:-1].split(', '))))
        continue
    assert kind in {'thm','def'}
    graph[name]=set(values.split())
    if kind=='thm': proofs.add(name)
assert len(summary)==1
n,axioms=summary[0]
assert n==len(proofs) and len(set(names))==len(names)>0
assert axioms <= {'propext','Classical.choice','Quot.sound'},axioms
if set(names)-proofs:
    raise ValueError(f'Entries missing from Lean: {sorted(set(names)-proofs)}')
declared=set(names)
for file in (base/'QuadraticTwists').glob('*.lean'):
    for i,s in enumerate(file.read_text().splitlines(),1):
        if re.search(r'\b(axiom|sorry|admit|native_decide|sorryAx|unsafe)\b',s):
            raise ValueError(f'Check {file}:{i} for a forbidden token')
        if re.search(r'^(\s*|@\[.*\]\s*)?(lemma|theorem)\s',s) and not re.search(r'^(lemma|theorem)\s',s):
            raise ValueError(f'Unindexed theorem at {file}:{i}')
def visit(start,stop):
    seen=set()
    stack=[start]
    while stack:
        x=stack.pop()
        if x in seen: continue
        seen.add(x)
        if x!=start and x in stop: continue
        stack.extend(graph.get(x,()))
    seen.remove(start)
    return seen
def relative_names(items):
    prefix = 'QuadraticTwists.'
    if any(not x.startswith(prefix) for x in items):
        raise ValueError('Unexpected external dependency in project report')
    return ' '.join(x[len(prefix):] for x in sorted(items))

lines=['theorem\tuses_public_proofs\tall_public_proof_dependencies\tproject_definitions']
for name in names:
    first=visit(name,declared)
    all_used=visit(name,set())
    definitions=sorted(x for x in all_used-proofs if x.startswith('QuadraticTwists.') and '._' not in x)
    lines.append('\t'.join([name,relative_names(first&declared),relative_names(all_used&declared),relative_names(definitions)]))
# Keep the four historical shards stable and append new declarations.
# Each build still regenerates every byte of every shard from Lean.
cuts = [i * 5409 // 4 for i in range(5)] + [len(names)]
assert len(names) >= cuts[-2]
for i in range(5):
    filename = 'dependencies.tsv' if i == 0 else f'dependencies-{i+1}.tsv'
    lo,hi = 1+cuts[i],1+cuts[i+1]
    (out/filename).write_text('\n'.join([lines[0]] + lines[lo:hi])+'\n')
status=(f'{len(names)} indexed public theorems present in the kernel environment.\n'
        f'{n} theorem declarations scanned, including private and generated helpers.\n'
        f'Transitive axiom union: {", ".join(sorted(axioms))}.\n'
        'Formal parameters remain premises. See statements.txt and docs/Status.md.\n')
(out/'audit.txt').write_text(status)
print(status,end='')

