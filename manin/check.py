"""Validate the handwritten work plan, then build and audit the Lean library."""
import csv
from pathlib import Path
import re
import subprocess
import sys
from graphlib import TopologicalSorter

import inventory

ROOT = Path(__file__).resolve().parent


def validate():
    rows = {}
    graph = {}
    checked = set()
    with (ROOT / "Dependencies.tsv").open(encoding="utf-8") as table:
        for row in csv.DictReader(table, delimiter="\t"):
            key = row["id"]
            if not all(row.values()) or None in row or key in rows:
                raise ValueError(f"malformed or duplicate entry {key}")
            rows[key] = row
            graph[key] = [] if row["requires"] == "-" else row["requires"].split(",")
            kind = row["kind"]
            states = {"data": {"open", "checked"}, "paper": {"open", "checked"},
                      "literature": {"reference"}, "lemma": {"checked"},
                      "reduction": {"checked"}}
            if row["status"] not in states[kind]:
                raise ValueError(f"invalid status for {key}")
            name = row["lean"]
            if name != "-" and not re.fullmatch(r"Manin\.[\w'.]+", name):
                raise ValueError(f"invalid Lean name for {key}")
            if row["status"] == "checked":
                if name == "-" or name in checked:
                    raise ValueError(f"missing or duplicate proof for {key}")
                checked.add(name)
            if kind == "literature" and graph[key]:
                raise ValueError("literature inputs must be external leaves")
    for key, deps in graph.items():
        for dep in deps:
            if dep not in rows:
                raise ValueError(f"{key} depends on unknown entry {dep}")
    list(TopologicalSorter(graph).static_order())
    sources = {p: p.read_text() for p in (ROOT / "Manin").rglob("*.lean")}
    sources[ROOT / "Manin.lean"] = (ROOT / "Manin.lean").read_text()
    names = set()
    definitions = set()
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace("/", ".") for p in sources}
    reachable = {"Manin"}
    for path, code in sources.items():
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", code):
            raise ValueError(f"review forbidden proof token in {path}")
        names.update("Manin." + n for n in re.findall(r"^\s*(?:lemma|theorem)\s+([\w'.]+)", code, re.M))
        definitions.update("Manin." + n for n in re.findall(
            r"^\s*(?:noncomputable\s+)?(?:def|abbrev)\s+([\w'.]+)", code, re.M))
        names.update("Manin." + n for n in re.findall(
            r"^\s*(?:noncomputable\s+)?instance\s+([A-Za-z][A-Za-z0-9_']*)\s*:", code, re.M))
        for n in re.findall(r"^@\[ext\]\s+structure\s+([A-Za-z][A-Za-z0-9_']*)\b[^\n]*\bwhere", code, re.M):
            names.update({f"Manin.{n}.ext", f"Manin.{n}.ext_iff"})
    # Anonymous typeclass instances in the explicit Haar and local Jacobian models acquire compiler names.
    # Keep their checked proof names here so plan validation agrees with the kernel audit.
    names.update({
        "Manin.instT2SpaceHomRhdSol",
        "Manin.instLocallyCompactSpaceHomRhdSol",
        "Manin.instSecondCountableTopologyHomRhdSol",
        "Manin.instIsTopologicalGroupHomRhdSol",
        "Manin.instIsMulLeftInvariantHomRhdSolHomRhdSolHaar",
        "Manin.instBorelSpaceHomRhdSol",
        "Manin.instSigmaFiniteRealHomRhdSolBase",
        "Manin.instSigmaFiniteSubtypeHomRhdSolMemSubgroupHomRhdSolStabKerMultiplicativeRealHomRhdSolLogHomRhdKerHaar",
        "Manin.instCountableSubtypeHomRhdSolMemSubgroupHomRhdSolGamma",
        "Manin.instIsMulRightInvariantHomRhdSolHomRhdSolHaar",
        "Manin.instMeasurableMul₂SubtypeHomRhdSolMemSubgroupHomRhdSolStab",
        "Manin.instIsMulRightInvariantSubtypeHomRhdSolMemSubgroupHomRhdSolStabKerMultiplicativeRealHomRhdSolLogHomRhdKerHaar",
        "Manin.instIsOpenPosMeasureHomRhdSolHomRhdSolHaar",
        "Manin.instIsHaarMeasureHomRhdSolHomRhdSolHaar",
        "Manin.instMeasurableInvSubtypeHomRhdSolMemSubgroupHomRhdSolStab",
        "Manin.instIsFiniteMeasureOnCompactsHomRhdSolHomRhdSolHaar",
        "Manin.instSigmaFiniteHomRhdSolHomRhdSolHaar",
        "Manin.instMeasurableMul₂SpecialLinearGroupFinOfNatNat_manin",
        "Manin.instMeasurableInvSpecialLinearGroupFinOfNatNatOfMeasurableNeg_manin",
    })
    todo = ["Manin"]
    while todo:
        code = sources[ROOT / (todo.pop().replace(".", "/") + ".lean")]
        for mod in re.findall(r"^import\s+(Manin\.[\w.]+)", code, re.M):
            if mod not in reachable:
                reachable.add(mod)
                todo.append(mod)
    if modules != reachable:
        raise ValueError(f"check library imports {modules ^ reachable}")
    if not names or not names <= checked or not checked <= names | definitions:
        raise ValueError(f"check theorem/data register missing={names - checked}, unknown={checked - names - definitions}")
    for row in rows.values():
        if row["status"] == "checked" and row["lean"] in definitions - names and row["kind"] != "data":
            raise ValueError(f"checked definition must be data: {row['id']}")
    print(f"{len(rows)} entries, {len(names)} theorem names, {len(checked - names)} checked data definitions, acyclic plan", flush=True)


if __name__ == "__main__":
    validate()
    inventory.validate()
    if sys.argv[1:] != ["--plan"]:
        subprocess.run(["lake", "build"], cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=ROOT, check=True)
