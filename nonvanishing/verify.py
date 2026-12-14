from pathlib import Path
import re,sys
names = [s.split()[-1] for s in Path('Audit.lean').read_text().splitlines() if s.startswith('#print axioms ')]
index = [s.split('\t')[-1] for s in Path('Theorems.tsv').read_text().splitlines()[1:]]
if names != index or len(names) != len(set(names)) or not names:
    raise SystemExit("Theorem index mismatch")
expected = {'propext','Classical.choice','Quot.sound'}
log = Path(sys.argv[1]).read_text()
matches = re.findall(r"'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
if [n for n,_ in matches] != names:
    raise SystemExit("Missing or unexpected axiom reports")
for name,axs in matches:
    bad = {a.strip() for a in axs.split(',') if a.strip()} - expected
    if bad:
        raise SystemExit(f"Unexpected dependencies of {name}: {bad}")
print(f"Passed axiom check for {len(names)} public theorems.")
