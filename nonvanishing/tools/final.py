"""Reconcile claim IDs, exact statements and transitive dependencies.
Regenerate verification/final.tsv only after reviewing the changed types.
The predicate search is a syntactic check. It cannot validate the source
of an input or infer that an arbitrary mathematical application is sound.
"""
from pathlib import Path
import argparse, csv, hashlib, re
import premises as p

base = Path(__file__).resolve().parents[1]
v = base/'verification'
reg = base/'docs'
args=argparse.ArgumentParser()
args.add_argument('--record',action='store_true')
record=args.parse_args().record
def require(test, message):
    if not test: raise SystemExit(message)
def digest(s):
    return hashlib.sha256(s.encode('utf8')).hexdigest()
def rows(path):
    with path.open(encoding='utf8') as f:
        yield from csv.reader(f,delimiter='\t',quoting=csv.QUOTE_NONE)
entries=list(rows(reg/'Final.tsv'))[1:]
ids = re.findall(r'^## Item (\d+\.\d+)\s*$', (reg/'Claims.md').read_text(), re.M)
expected = {n for n in ids if int(n.split('.')[0]) <= 21}
require(len(ids)==38 and len(expected)==28 and {n for n,_ in entries}==expected, 'Incomplete item mapping')
names=[x for _,x in entries]
require(len(names)==len(set(names)), 'Duplicate registered declaration')
tracked=p.endpoints(base/'tools/coverage.py')
require(set(names)<=tracked, f'No direct checks for {set(names)-tracked}')
theorems=list(rows(base/'Theorems.tsv'))[1:]
loc={n:(f,l) for f,l,n in theorems}
text=(v/'statements.txt').read_text()
bounds=list(re.finditer(r'^@?(QuadraticTwists\.[^\s:]+)\s+:',text,re.M))
require([x[1] for x in bounds]==[row[-1] for row in theorems], 'Elaborated theorem names or order differ')
types={x[1]:text[x.start():bounds[i+1].start() if i+1<len(bounds) else None].strip()
       for i,x in enumerate(bounds)}
preds,decls=p.load_dump(v/'premises.tsv')
hyps={n:h for n,c,h in decls}
classes=p.table(reg/'Premises.md')
ob={p.PREF+n for n,c in classes.items() if c=='obligation'}
require(len(ob)==7, 'Review and reclassify the seven historical obligations')
# These intermediary predicates are not allowed to become direct inputs
# just because the fixed-point pass finds a producer somewhere else.
ban=ob | {p.PREF+'Arithmetic.Joint.LogTilt.RankProfile.'+n for n in
    ('FirstTrace','MixedTrace','FirstCoefficients','MixedCoefficients','TestData','allClips')}
obsolete=set()
# A predicate can occur inside a proof when its value has been derived.
# Check the constructor and the site that supplies the internal argument.
supply={
    'Arithmetic.ProductTail.IntegralBound':{'Arithmetic.ProductTail.integral_bound','Arithmetic.ProductTail.mixed_trace'},
    'Arithmetic.RankReduction.ExpansionAt':{'Arithmetic.RankReduction.expansion_at','Arithmetic.RankReduction.equation_rank_of_inputs_free'},
    'Arithmetic.RankReduction.DiagonalBound':{'Arithmetic.RankReduction.diagonal_bound','Arithmetic.RankReduction.equation_rank_free'},
    'Residue.CoefficientLimits':{'Arithmetic.Joint.LogTilt.RankProfile.clipped_coefficients',
        'Arithmetic.Joint.LogTilt.RankProfile.clips_of_modes'}}
rp='Arithmetic.Joint.LogTilt.RankProfile.'
obsolete.update(rp+k for k in ('mixed_all','rank_theorem','derivative_theorem'))
d={}
for f in sorted(v.glob('dependencies*.tsv')):
    for row in list(rows(f))[1:]:
        n=row[0]
        require(n not in d, 'Repeated dependency row '+n)
        if n in names: d[n]=row
out=['item\tdeclaration\tfile\tline\tstatement_sha256\tdependency_row_sha256\tpublic_proofs\tproject_predicates_in_binders\tobligation_names_inside_proof']
for i,n in entries:
    require(n in hyps and n in types and n in d and n in loc,'Missing '+n)
    hit=hyps[n]&ban
    require(not hit,f'{n} takes a manuscript predicate: {hit}')
    path=set(d[n][2].split())
    require(not path&obsolete, f'{n} uses a retired derivation: {path&obsolete}')
    defs=set(d[n][3].split())
    internal=sorted(p.PREF+x for x in defs if p.PREF+x in ob)
    for item in internal:
        key=item.removeprefix(p.PREF)
        require(key in supply and supply[key]<=path,f'{n} lacks an approved supplier for {key}')
    if 'Residue.conditional_rank' in path:
        require(path & {rp+'rank_count','RankTail.lower_one'} and supply['Residue.CoefficientLimits']<=path, 'Rank route lacks its clipped law')
    if n.endswith(('polynomial_moments','polynomial_moments_continuous','polynomial_moments_smooth')):
        require('Residue.CoefficientLimits' not in defs,'Clipped-law premise in polynomial proof')
    if n.endswith(('polynomial_moments_continuous','polynomial_moments_smooth')):
        require(p.PREF+'Rank.Test' not in hyps[n] and 'Rank.Test' not in types[n],
                f'Cutoff assumption at {n}')
        # Compare the entire elaborated statement with the parent, permitting
        # only the theorem name and the two profile conditions to change.
        old=p.PREF+rp+'polynomial_moments'
        signature = 'ContinuousOn' if n.endswith('_continuous') else 'ContDiffOn ℝ (↑⊤)'
        normalized=types[n].replace(n,old,1)
        for x in ('g','f'):
            param=f'{signature} {x} (Set.Icc 0 a)'
            require(normalized.count(param)==1, f'Review the closed interval binder for {x} in {n}')
            normalized=normalized.replace(param,f'QuadraticTwists.Rank.Test a {x}')
        require(normalized.split()==types[old].split(),f'Unexpected statement change in {n}')
    out.append('\t'.join([i,n,*loc[n],digest(types[n]),digest('\t'.join(d[n])),str(len(path)),
                        ' '.join(sorted(hyps[n])),' '.join(internal)]))
data='\n'.join(out)+'\n'
if record: (v/'final.tsv').write_text(data)
require(data==(v/'final.tsv').read_text(),'Registered evidence differs. Review the change before recording it.')
print(f'{len(entries)} declarations for {len(expected)} items, all directly tracked. No prohibited direct binder or retired proof.')
print('Dependencies in the last column can be discharged inside a proof. Inspect the proof terms and the scope notes.')
