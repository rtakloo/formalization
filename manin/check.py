"""Validate the handwritten work plan, then build and audit the Lean library."""
import csv
from pathlib import Path
import re
import subprocess
import sys
from graphlib import TopologicalSorter

import inventory

ROOT = Path(__file__).resolve().parent


def declared_names(code):
    """Read declared names with their Lean namespace; sections do not add a prefix."""
    frames = []
    names = set()
    definitions = set()
    for line in code.splitlines():
        opened = re.match(r"^\s*(?:noncomputable\s+)?(namespace|section)(?:\s+([\w'.]+))?\s*$", line)
        if opened:
            frames.append((opened[1], opened[2] or ""))
            continue
        if re.match(r"^\s*end(?:\s+[\w'.]+)?\s*$", line):
            if not frames:
                raise ValueError("unmatched Lean namespace or section end")
            frames.pop()
            continue
        prefix = ".".join(value for kind, value in frames if kind == "namespace")
        if not prefix.startswith("Manin"):
            continue
        theorem = re.match(r"^\s*(?:@\[[^\]]+\]\s*)*(?:lemma|theorem)\s+([\w'.]+)", line)
        definition = re.match(r"^\s*(?:noncomputable\s+)?(?:def|abbrev)\s+([\w'.]+)", line)
        instance = re.match(r"^\s*(?:(?:noncomputable\s+)?instance|local\s+instance)\s+([A-Za-z][A-Za-z0-9_']*)\b", line)
        structure = re.match(r"^@\[ext\]\s+structure\s+([A-Za-z][A-Za-z0-9_']*)\b[^\n]*\bwhere", line)
        if theorem:
            names.add(theorem[1].removeprefix("_root_.") if theorem[1].startswith("_root_.")
                      else f"{prefix}.{theorem[1]}")
        if definition:
            definitions.add(definition[1].removeprefix("_root_.") if definition[1].startswith("_root_.")
                            else f"{prefix}.{definition[1]}")
        if instance:
            names.add(f"{prefix}.{instance[1]}")
        if structure:
            names.update({f"{prefix}.{structure[1]}.ext", f"{prefix}.{structure[1]}.ext_iff"})
    return names, definitions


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
        file_names, file_definitions = declared_names(code)
        names.update(file_names)
        definitions.update(file_definitions)
    # These named local instances inhabit Type-valued classes, so Lean records
    # them as definitions. The syntax-only declaration reader otherwise groups
    # them with Prop-valued instances such as layerUTNChar.
    data_instances = {
        "Manin.homQimAdd", "Manin.homQimAlg", "Manin.homQimAlgSub",
        "Manin.homQimMonoid", "Manin.homQimMul", "Manin.homQimRing",
        "Manin.homQdiSmul", "Manin.homQdiModule", "Manin.homQicAlg",
        "Manin.homQicSmul", "Manin.homQicModule",
        "Manin.homQsoAction", "Manin.homQabGroup", "Manin.homQacMatrix",
    }
    names.difference_update(data_instances)
    definitions.update(data_instances)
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
