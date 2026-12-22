#!/usr/bin/env python3
"""Check the premise surface against docs/Premises.md and docs/External.md.

A predicate counts as discharged when some theorem or definition concludes
it with no undischarged predicate among its own hypotheses, taken as a
least fixed point.  Everything else is a premise.  The surface is the set
of premises that the endpoints tracked in tools/coverage.py take as
hypotheses.  Every entry of the surface must appear in docs/Premises.md,
and every entry classified there as external must have a row in
docs/External.md.  Reads verification/premises.tsv, which
`lake env lean tools/Premises.lean` writes.
"""
import os, re, sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DUMP = os.path.join(HERE, "verification", "premises.tsv")
PREF = "QuadraticTwists."


def load_dump(path):
    cands, decls = set(), []
    with open(path, encoding="utf-8") as f:
        for line in f:
            p = line.rstrip("\n").split("\t")
            if p[0] == "C" and len(p) >= 2:
                cands.add(p[1])
            elif p[0] == "D" and len(p) >= 4:
                decls.append((p[1], p[2], {x for x in p[3].split(",") if x}))
            elif p[0] not in ("C", "D"):
                sys.exit(f"premises.py: unexpected line in {path}: {line[:60]!r}")
    return cands, decls


def discharged(decls):
    """Least fixed point: concluded with every hypothesis already discharged."""
    out = set()
    while True:
        grew = False
        for _, concl, hyps in decls:
            if concl != "-" and concl not in out and hyps <= out:
                out.add(concl)
                grew = True
        if not grew:
            return out


def endpoints(path):
    src = open(path, encoding="utf-8").read()
    names = dict(re.findall(r'^(\w+)\s*=\s*"([^"]*)"', src, re.M))
    out = set()
    for m in re.finditer(r"check\(\s*([^,]+?)\s*,", src):
        parts = [p.strip() for p in m.group(1).split("+")]
        whole = ""
        for p in parts:
            if p.startswith('"'):
                whole += p.strip('"')
            elif p in names:
                whole += names[p]
            else:
                whole = None
                break
        if whole:
            out.add(PREF + whole)
    return out


def table(path):
    """The classified predicates of docs/Premises.md, by name."""
    out = {}
    for line in open(path, encoding="utf-8"):
        m = re.match(r"\|\s*`([^`]+)`\s*\|\s*([A-Za-z]+)\s*\|", line)
        if m:
            out[m.group(1)] = m.group(2)
    return out


def documented(path):
    """The interfaces named in the first column of docs/External.md."""
    out = set()
    for line in open(path, encoding="utf-8"):
        m = re.match(r"\|\s*`([^`]+)`", line)
        if m:
            for name in re.findall(r"`([^`]+)`", line.split("|")[1]):
                out.add(name)
    return out


def suffix(name, row):
    a, b = name.split("."), row.split(".")
    return len(b) <= len(a) and a[len(a) - len(b):] == b


def main():
    if not os.path.exists(DUMP):
        sys.exit("premises.py: verification/premises.tsv is missing; run "
                 "lake env lean tools/Premises.lean > verification/premises.tsv")
    cands, decls = load_dump(DUMP)
    done = discharged(decls)
    prem = cands - done
    hyps = {n: h for n, _, h in decls}
    eps = endpoints(os.path.join(HERE, "tools", "coverage.py"))
    missing_eps = sorted(e for e in eps if e not in hyps)
    surface = set()
    for e in eps:
        surface |= hyps.get(e, set()) & prem
    short = sorted(c[len(PREF):] if c.startswith(PREF) else c for c in surface)
    classes = table(os.path.join(HERE, "docs", "Premises.md"))
    ext = documented(os.path.join(HERE, "docs", "External.md"))
    fail = []
    for name in short:
        kind = classes.get(name)
        if kind is None:
            fail.append(f"{name}: in the premise surface, absent from docs/Premises.md")
        elif kind == "external" and not any(suffix(name, r) for r in ext):
            fail.append(f"{name}: classified external, no row in docs/External.md")
    for name, kind in sorted(classes.items()):
        if name not in short:
            fail.append(f"{name}: in docs/Premises.md, no longer in the premise surface")
    print(f"{len(cands)} predicates, {len(done)} discharged, {len(prem)} premises")
    print(f"{len(eps)} tracked endpoints, {len(missing_eps)} absent from the dump")
    print(f"premise surface: {len(short)}")
    by = {}
    for name in short:
        by.setdefault(classes.get(name, "UNCLASSIFIED"), []).append(name)
    for kind in sorted(by):
        print(f"  {kind}: {len(by[kind])}")
    if fail:
        for line in fail:
            print("FAIL " + line)
        sys.exit(1)
    print("Every premise of the surface is classified, and every external one is recorded.")


if __name__ == "__main__":
    main()
