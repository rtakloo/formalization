"""Check the Hilbert extension against the classical project's Lean environment."""
import argparse
import csv
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
# These three modules declare no indexed theorems. Insert them in import order.
AFTER = {
    "HilbertConjugateHomeo": "HilbertTraceModel",
    "HilbertShellAlgebra": "HilbertShellSpecialize",
    "HilbertAwayProduct": "HilbertAwayTensor",
}
UNION = '''import PremiseAudit
open Lean Elab Command
elab "#union_axioms" : command => do
  let env ← getEnv
  let names ← IO.FS.lines "wanted"
  let mut s : CollectAxioms.State := {}
  let mut cnt := 0
  for n in names do
    let nm := n.toName
    match env.find? nm with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing or not a theorem: {nm}"
    let (_, s') := ((CollectAxioms.collect nm).run env).run s
    s := s'
    cnt := cnt + 1
  IO.println s!"CHECKED {cnt} theorems; union of transitive axioms: {s.axioms}"
#union_axioms

'''


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def inventory(root):
    with (root / "coord/Index.tsv").open(encoding="utf-8") as f:
        rows = [(r["module"], r["theorem"]) for r in csv.DictReader(f, delimiter="\t")]
    names = [name for _, name in rows]
    require(len(set(names)) == len(names) == 5828, "Expected 5,828 distinct theorem names")
    modules = []
    for mod in dict.fromkeys(m for m, _ in rows):
        modules.append(mod)
        if mod in AFTER:
            modules.append(AFTER[mod])
    require(len(set(modules)) == len(modules) == 1541 and
            set(modules) == {p.stem for p in root.glob("Hilbert*.lean")},
            "Module list differs from the release inventory")
    declarations = []
    seen = set()
    for mod in modules:
        text = (root / (mod + ".lean")).read_text(encoding="utf-8")
        deps = set(re.findall(r"^import (Hilbert\w+)", text, re.M))
        require(deps <= seen, f"{mod} has missing or out-of-order imports {deps - seen}")
        seen.add(mod)
        # All indexed declarations use column-one namespace, end and theorem lines.
        stack = []
        for kind, name in re.findall(r"^(namespace|end|theorem)[ \t]+(\S+)", text, re.M):
            if kind == "namespace":
                stack.append(name)
            elif kind == "end" and stack and name == stack[-1]:
                stack.pop()
            elif kind == "theorem":
                declarations.append((mod, ".".join(stack + [name])))
    require(declarations == rows, "Theorem index differs from source")
    return modules, names


def make_audit(out, modules, names):
    (out / "wanted").write_text("\n".join(names) + "\n", encoding="utf-8")
    imports = "".join(f"import {m}\n" for m in modules)
    checks = "".join(f"#premises {n}\n" for n in names)
    (out / "Combined.lean").write_text(imports + UNION + checks, encoding="utf-8")


def check_report(report, names):
    match = re.match(r"CHECKED (\d+) theorems; union of transitive axioms: #\[([^\]]*)\]", report)
    require(match and int(match[1]) == len(names), "Incomplete axiom audit")
    require(set(match[2].split(", ")) == {"Classical.choice", "propext", "Quot.sound"},
            f"Unexpected transitive axioms {match[2]}")
    require(re.findall(r"^THEOREM (\S+)", report, re.M) == names, "Premise report differs from index")
    count = len(re.findall(r"^INPUT ", report, re.M))
    require(count == 30234, f"Unexpected number of outer proposition binders {count}")
    print(match[0])
    print(f"Checked {count:,} outer proposition binder occurrences")


def run(args, out):
    modules, names = inventory(ROOT)
    print(f"Source and index agree on {len(modules):,} modules and {len(names):,} theorems")
    make_audit(out, modules, names)
    paths = [out]
    if args.checkpoint:
        objects = args.checkpoint.resolve()
        for mod in modules:
            require((objects / (mod + ".olean")).is_file(), f"Missing checkpoint object for {mod}")
        paths.append(objects)
    if args.dry_run:
        print("Static checks only. Lean was not run.")
        return

    base = args.base.resolve()
    require((base / "lakefile.toml").is_file(), f"No classical Lake project in {base}")
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=base, text=True).strip()
    paths.extend((base / p).resolve() for p in lake_path.split(os.pathsep) if p)
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=base, text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))

    def lean(*arguments, **options):
        subprocess.run([Path(prefix) / "bin/lean", *arguments], cwd=out, env=env,
                       check=True, **options)

    def compile_module(mod):
        lean("--root=" + str(ROOT), "-o", out / (mod + ".olean"), ROOT / (mod + ".lean"))

    if args.checkpoint:
        print("Using supplied objects. Their correspondence to source must be verified separately.")
    else:
        for i, mod in enumerate(modules, 1):
            print(f"[{i}/{len(modules)}] {mod}", flush=True)
            compile_module(mod)
    compile_module("PremiseAudit")
    lean(ROOT / "Regression.lean")
    print("Regression passed", flush=True)
    log = out / "Combined.log"
    with log.open("w", encoding="utf-8") as f:
        try:
            lean(out / "Combined.lean", stdout=f)
        except subprocess.CalledProcessError:
            print(log.read_text(encoding="utf-8")[-4000:])
            raise
    report = log.read_text(encoding="utf-8")
    check_report(report, names)
    if args.premises:
        with args.premises.open("x", encoding="utf-8") as f:
            f.write(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=ROOT.parent / "nonvanishing",
                        help="classical Lake project, already built")
    parser.add_argument("--checkpoint", type=Path,
                        help="use trusted Hilbert .olean files from DIR instead of rebuilding", metavar="DIR")
    parser.add_argument("--premises", type=Path, help="save the combined audit to a new file")
    parser.add_argument("--dry-run", action="store_true", help="check the inventory without Lean")
    options = parser.parse_args()
    if options.premises and options.premises.exists():
        parser.error("choose a new output path for --premises")
    with tempfile.TemporaryDirectory(prefix="hilbert-") as folder:
        run(options, Path(folder))
