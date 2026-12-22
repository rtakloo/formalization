"""Compare individual reports to transitive axiom sets using reverse reachability.
Run with tools/check-axioms.sh after the normal build. Cycles among declarations
are handled by revisiting a vertex only on learning of an additional axiom.
"""
from pathlib import Path as P
from collections import defaultdict,Counter
import re,sys
tmp=P(sys.argv[1])
reverse=defaultdict(list)
seen=set()
roots=set()
axioms=set()
with (tmp/'proofgraph.tsv').open() as fh:
 for line in fh:
  k,x,*xs=line.rstrip('\n').split('\t')
  if k=='root':roots.add(x)
  elif k=='axiom':axioms.add(x)
  else:
   assert k=='dep' and x not in seen,(k,x)
   seen.add(x)
   for y in xs:
    if y: reverse[y].append(x)
assert not set(reverse)-seen and roots<=seen and axioms=={'propext','Classical.choice','Quot.sound'}
assert int(P('verification/audit.txt').read_text().splitlines()[1].split()[0])==len(roots)
print('Reachable constants',len(seen),'project proofs',len(roots))
reached=defaultdict(set)
for a in axioms:
 stack=[a]
 while stack:
  x=stack.pop()
  if a in reached[x]: continue
  reached[x].add(a)
  stack.extend(reverse.get(x,[]))
public=[r.split('\t')[-1] for r in P('Theorems.tsv').read_text().splitlines()[1:]]
assert len(public)==len(set(public)) and set(public)<=roots
print('Public theorems',len(public))
print('Distribution for all proof roots',Counter(tuple(sorted(reached[n])) for n in roots))
with (tmp/'per-theorem.tsv').open('w') as out:
 out.write('declaration\ttransitive_axioms\n')
 for n in sorted(roots):out.write(n+'\t'+' '.join(sorted(reached[n]))+'\n')
check=re.findall(r"'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",(tmp/'selected.txt').read_text())
assert [n for n,_ in check]==[s.split('\t')[1]for s in P('docs/Final.tsv').read_text().splitlines()[1:]]
for n,l in check:
 assert reached[n]=={a.strip() for a in l.split(',') if a},n
print('All',len(check),'direct #print axioms reports agree with reverse graph traversal.')
