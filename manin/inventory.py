"""Check the v1 statement register and render a human-readable index.

Run with no arguments for local checks. Optional --tex and --pages repeat
the checks against Manin-tori.tex and one PDF text page per form feed.
"""
import argparse
import csv
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
REGISTER = ROOT / "Inventory.tsv"
INDEX = ROOT / "docs" / "Inventory.md"
TEX_SHA = "40d7d4a1e57359762532806fe6b1cf32b20e38446965fe6b3e9da9a8bb09afc3"
PDF = "https://arxiv.org/pdf/2612.37749v1"
KINDS = {"defn": "Definition", "prop": "Proposition", "thm": "Theorem",
         "coro": "Corollary", "lemm": "Lemma", "exam": "Example", "rem": "Remark"}
COUNTS = Counter(Theorem=12, Proposition=22, Lemma=35, Corollary=18,
                 Definition=3, Example=6, Remark=7)
FIELDS = "number kind part section page tex_first tex_last label sha256 topic".split()


def extract(path):
    """Parse this exact edition, including its one hand-set theorem."""
    data = path.read_bytes()
    if sha256(data).hexdigest() != TEX_SHA:
        raise ValueError("Expected unmodified arXiv v1 Manin-tori.tex")
    lines = data.decode().splitlines(keepends=True)
    section, sub, part = 0, 0, 0
    for i, line in enumerate(lines):
        if line.startswith(r"\paperpart{"):
            part += 1
        if line.startswith(r"\section{"):
            section += 1
            sub = 0
        env = re.match(r"\\begin\{(defn|prop|thm|coro|lemm|exam|rem)\}", line)
        sec = "A" if section == 43 else str(section) if section else "Intro"
        if env:
            sub += 1
            number = f"{sec}.{sub}" if section else str(sub)
            kind = KINDS[env[1]]
            end = next(j for j in range(i, len(lines)) if r"\end{" + env[1] + "}" in lines[j])
            label = re.match(r"\s*(?:\[.*?\])?\s*\\label\{([^}]+)\}",
                             "".join(lines[i:end+1])[env.end():])
            key = label[1] if label else "-"
        elif line.startswith(r"{\bf Theorem $(\mathrm V_0)$.}"):
            number, kind, key = "V0", "Theorem", "nt:heightineq"
            end = next(j for j in range(i, len(lines)) if "depend on the chosen metrics." in lines[j])
        else:
            continue
        group = "Appendix" if sec == "A" else ["Intro", "I", "II", "III", "IV", "V", "VI"][part]
        yield dict(number=number, kind=kind, part=group, section=sec, tex_first=str(i+1),
                   tex_last=str(end+1), label=key,
                   sha256=sha256("".join(lines[i:end+1]).encode()).hexdigest())


def page_matches(row, page):
    num = "(V0)" if row["number"] == "V0" else row["number"]
    prefix = row["kind"] + " " + num
    return any(line.startswith((prefix + ".", prefix + " (")) for line in page.splitlines())


def render(rows):
    out = ["# Numbered results in arXiv:2612.37749v1", "",
           "The [paper](" + PDF + ") has **86 numbered results** in the usual theorem, "
           "proposition, lemma and corollary environments. The separately typeset Theorem "
           "(V₀) brings the result count to **87**. Including 3 definitions, 6 examples and "
           "7 remarks gives **103 entries**. The links open the published PDF at each heading.",
           "", "Topics are editorial summaries. The [register](../Inventory.tsv) gives TeX labels, "
           "inclusive statement lines and SHA-256 digests. See [verification notes](InventoryNotes.md) "
           "for exclusions and reproduction. Formalization status is tracked separately in the "
           "[dependency register](../Dependencies.tsv).", "",
           "| Part | Theorems | Propositions | Lemmas | Corollaries | Other | Total |",
           "|---|---:|---:|---:|---:|---:|---:|"]
    groups = {"Intro": "Introduction", "I": "Heights, measures and rational points",
              "II": "Solvable groups", "III": "Bruhat cells", "IV": "Spherical homogeneous spaces",
              "V": "Semisimple groups", "VI": "Examples", "Appendix": "The height inequality"}
    for group in [*groups, "Total"]:
        c = Counter(r["kind"] for r in rows if r["part"] == group or group == "Total")
        values = [c[k] for k in ("Theorem", "Proposition", "Lemma", "Corollary")]
        total = sum(c.values())
        out.append("| " + " | ".join(map(str, [group, *values, total-sum(values), total])) + " |")
    last = None
    for r in rows:
        g = r["part"]
        if last != g:
            title = groups[g] if g == "Intro" else f"{g} · {groups[g]}"
            out.extend(["", f"## {title}", "", "| Item | Topic | PDF | TeX lines |",
                        "|---|---|---:|---:|"])
            last = g
        num = "(V₀)" if r["number"] == "V0" else r["number"]
        out.append(f"| {r['kind']} {num} | {r['topic']} | [{r['page']}]({PDF}#page={r['page']}) "
                   f"| {r['tex_first']}–{r['tex_last']} |")
    return "\n".join(out) + "\n"


def validate(tex=None, pages=None, write=False):
    with REGISTER.open(encoding="utf-8") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    if Counter(r["kind"] for r in rows) != COUNTS or len({r["number"] for r in rows}) != 103:
        raise ValueError("Incorrect counts or duplicate numbers")
    if {r["section"] for r in rows} != {"Intro", "A", *map(str, range(1, 43))}:
        raise ValueError("Section coverage mismatch")
    last, page = 0, 0
    for r in rows:
        if (list(r) != FIELDS or not all(r.values()) or not last < int(r["tex_first"]) <= int(r["tex_last"])
                or not max(1, page) <= int(r["page"]) <= 172 or not re.fullmatch("[0-9a-f]{64}", r["sha256"])):
            raise ValueError(f"Malformed row {r['number']}")
        last, page = int(r["tex_last"]), int(r["page"])
    if tex:
        actual = [{k: v for k, v in r.items() if k not in ("topic", "page")} for r in rows]
        if list(extract(tex)) != actual:
            raise ValueError("TeX extraction differs from register")
    if pages:
        text = pages.read_text(encoding="utf-8").rstrip("\f").split("\f")
        if len(text) != 172:
            raise ValueError("Expected 172 pages")
        for r in rows:
            if not page_matches(r, text[int(r["page"])-1]):
                raise ValueError(f"Check PDF heading {r['number']}")
    if write:
        INDEX.write_text(render(rows), encoding="utf-8")
    elif INDEX.read_text(encoding="utf-8") != render(rows):
        raise ValueError("Run python3 inventory.py --render after reviewing register changes")
    print("103 entries across introduction, 42 sections and Appendix A", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex", type=Path)
    parser.add_argument("--pages", type=Path)
    parser.add_argument("--render", action="store_true")
    args = parser.parse_args()
    validate(args.tex, args.pages, args.render)
