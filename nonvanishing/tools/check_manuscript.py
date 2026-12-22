"""Check the December 22 manuscript against the published Lean registers.

Read the author's TeX file, optionally with its LaTeX .aux file. No TeX
commands are executed. This tests textual identity and recorded locations.
The mathematical interpretation of each declaration needs separate review.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re

base = Path(__file__).resolve().parents[1]
docs = base / "docs"
revision = "64f7b49167c2e230a89b7a0c44d179080fa2a5ca"
source_sha = "187c6a9f43aa7fac0dc0346617cb036c74308a9f25ef9764b5b0c23820be444a"
bib_sha = "c6c661331423212b43f532239b5571b6a5735e917499e3d19d819e84c44a5d97"


def require(test, message):
    if not test:
        raise SystemExit(message)


def table(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tex", type=Path)
    parser.add_argument("aux", type=Path, nargs="?")
    parser.add_argument("--bib", type=Path, help="also compare the local BibTeX file")
    args = parser.parse_args()
    raw = args.tex.read_bytes()
    require(sha256(raw).hexdigest() == source_sha, "Source differs from the December 22, 10:41:37 CST submission.")
    tex = raw.decode("utf-8")
    lines = tex.splitlines()
    claims = (docs / "Claims.md").read_text(encoding="utf-8")
    status = (docs / "Status.md").read_text(encoding="utf-8")
    require(revision in status and source_sha in status, "Check the source identifiers in Status.md.")
    notice = (docs / "PaperStatement.tex").read_text(encoding="utf-8").split("\n", 1)[1].strip()
    require(notice == "\n".join(lines[455:488]) and revision[:10] in notice, "Remark 1.6 differs.")
    locations = table(docs / "Submission.tsv")
    require(len(locations) == len({r["item"] for r in locations}) == 38, "Expected 38 distinct items.")
    if args.aux:
        aux = args.aux.read_text(encoding="utf-8")
        labels = {lab: (num, page) for lab, num, page in
                  re.findall(r"\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}", aux)}
    for row in locations:
        item, label, page = row["item"], row["label"], row["page"]
        start, end = map(int, row["submission_lines"].split("-"))
        block = "\n".join(lines[start-1:end]).strip()
        require(sha256(block.encode()).hexdigest() == row["statement_sha256"], f"Block {item} differs.")
        require(r"\label{" + label + "}" in block, f"Label mismatch at {item}.")
        part = claims.partition(f"## Item {item}\n")[2].split("\n## Item ", 1)[0]
        require(block in part and f"{item}, page {page}, TeX lines {start}–{end}." in part,
                f"Check item {item} in Claims.md.")
        if args.aux:
            require(labels.get(label) == (item, page), f"Number or page differs at {label}.")
    print("Verified the source hash, Remark 1.6 and 38 statement blocks" +
          (" with page numbers." if args.aux else ". Page numbers require the optional .aux file."))

    citations = Counter()
    for match in re.finditer(r"\\cite(?:\[([^\]]*)\])?\{([^}]+)\}", tex):
        prior = tex[:match.start()]
        section = str(prior.count(r"\section{"))
        line = str(1 + prior.count("\n"))
        for key in match[2].split(","):
            citations[key.strip(), section, line, " ".join((match[1] or "").split())] += 1
    ledger = Counter((r["key"], r["section"], r["submission_line"], r["locator"])
                     for r in table(docs / "SubmissionCitations.tsv"))
    require(ledger == citations and sum(ledger.values()) == 142, "Check SubmissionCitations.tsv.")
    bib_raw = (docs / "Submission.bib").read_bytes()
    require(sha256(bib_raw).hexdigest() == bib_sha, "The archived submission bibliography differs.")
    if args.bib:
        require(args.bib.read_bytes() == bib_raw, "Local bibliography differs from the archived copy.")
        print("Local and archived bibliographies agree.")
    bib = bib_raw.decode("utf-8")
    keys = re.findall(r"^@\w+\s*\{\s*([^,\s]+)\s*,", bib, re.M)
    require(len(keys) == 60 and set(keys) == {c[0] for c in citations}, "Check the bibliography keys.")
    print("Verified all 142 citation locations and 60 bibliography keys.")

    classical = {r["item"] for r in locations if int(r["item"].split(".")[0]) <= 21}
    targets = table(docs / "Final.tsv")
    require(len(classical) == 28 and {r["item"] for r in targets} == classical,
            "Check the scope of the classical register.")
    evidence = table(base / "verification" / "final.tsv")
    require(len(targets) == 61 and targets == [{k: r[k] for k in ("item", "declaration")} for r in evidence],
            "Final.tsv and verification/final.tsv differ.")
    index = {(r["name"], r["file"], r["line"]) for r in table(base / "Theorems.tsv")}
    for row in evidence:
        item, decl, filename, line = (row[k] for k in ("item", "declaration", "file", "line"))
        require((decl, filename, line) in index, f"Missing index entry for {decl}.")
        part = claims.partition(f"## Item {item}\n")[2].split("\n## Item ", 1)[0]
        short = decl.rsplit(".", 1)[-1]
        require(f"[`{short}`](../{filename}#L{line})" in part, f"Check the Lean link for {decl}.")
    print("Verified 61 registered Lean declarations and their source links for 28 classical items.")


if __name__ == "__main__":
    main()
