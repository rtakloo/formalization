"""Regenerate the project import list and the public statement inventory."""
from pathlib import Path
import re,sys

base = Path(__file__).resolve().parents[1]
# Append the supplementary modules after the parent's inventory, so that
# the original declarations retain their order and their shard boundaries.
supplements = {'ZPolynomialMoments', 'ZStationaryPhase', 'ZWindowLaws'}
modules=sorted((base/'QuadraticTwists').glob('*.lean'),
               key=lambda f: (2 if f.stem.startswith("ZZ") else int(f.stem in supplements), f.name))
theorems=[]
for f in modules:
    ns=[]
    for i,s in enumerate(f.read_text().splitlines(),1):
        if s.startswith('namespace '): ns.append(s.split()[1])
        if s.startswith('end '): ns.pop()
        m=re.match(r'^(?:theorem|lemma) ([^ {(:]+)',s)
        if m: theorems.append((str(f.relative_to(base)),i,'.'.join(ns+[m[1]])))
    assert not ns,(f,ns)

outputs={
'QuadraticTwists.lean': ''.join('import QuadraticTwists.'+f.stem+'\n' for f in modules),
'Theorems.tsv': 'file\tline\tname\n'+''.join(f'{f}\t{i}\t{name}\n' for f,i,name in theorems),
'Audit.lean': 'import QuadraticTwists\n\n'+'\n'.join('#print axioms '+n for _,__,n in theorems)+'\n',
'Statements.lean': 'import QuadraticTwists\n\n'+'\n'.join('#check @'+n for _,__,n in theorems)+'\n',
}
for f,content in outputs.items():
    if '--check' in sys.argv:
        assert (base/f).read_text()==content,f'{f} needs regeneration'
    else:
        (base/f).write_text(content)
print(len(modules), 'modules,',len(theorems),'public theorem declarations')

