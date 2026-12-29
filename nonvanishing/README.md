# Quadratic twists in a single weight

The [claim register](docs/Claims.md) follows the December 22, 2026 attribution revision of
Ramin Takloo-Bighash’s *Quadratic twists of modular and Hilbert modular forms in
a single weight*. Remark 1.6 cites [`64f7b49167`](https://github.com/rtakloo/formalization/tree/64f7b49167c2e230a89b7a0c44d179080fa2a5ca/nonvanishing). See [Status.md](docs/Status.md)
for the source hash and a guide to the proofs.

The classical verification covers Sections 1–21 relative to the [stated
hypotheses](docs/Premises.pdf). For [Proposition 21.2](docs/Claims.md#item-21-2)
the two profiles may be chosen independently and need not vanish at the
right endpoint. [Theorem 21.1](docs/Claims.md#item-21-1) retains the earlier
optimization with cutoff profiles. The [Hilbert modular development](../hilbert/README.md)
covers Sections 22–30 and uses this classical library.

## Reproduce

Use the pinned Lean 4.19.0 toolchain and the checked-in manifest (Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`). From `nonvanishing/` run

```bash
lake exe cache get
bash check.sh
bash tools/check-axioms.sh
lake env lean tools/Edge.lean
sha256sum -c SHA256SUMS
```

The script checks all imports, builds the library and obtains fresh
declaration, statement, predicate and dependency evidence. It compares
the dumps with the tracked files and runs the regression and
[final declaration](docs/Final.tsv) checks. The second script records every dependency edge reached by Lean’s
axiom collector and traverses the graph in reverse from the three axioms.
It reproduces [each proof’s axiom set](verification/per-theorem.tsv) and
compares the 61 selected sets with direct Lean `#print axioms` output.
The separate Edge.lean test runs eight checks, including four applications.
They cover a nonzero endpoint and an exact degree-zero calculation. The longer command `bash check.sh --individual` uses separate Lean
reports for all indexed public theorems. To refresh evidence after a reviewed source
change, run `python3 tools/index.py`, then `bash check.sh --record`.
Review every changed type and the [final evidence](verification/final.tsv)
before updating checksums. Dependencies are split into five files.
The first four retain their historical boundaries.

## Verification material

- [Theorem and source index](Theorems.tsv)
- [Elaborated types](verification/statements.txt)
- [Kernel audit](verification/audit.txt)
- [Predicate list and counting method](docs/Premises.md)
- [External inputs](docs/External.md)
- [Comparison with Iwaniec and Sarnak, Theorems 9 and 10](docs/External.md#iwaniec-and-sarnak)
- [Proof notes](docs/proofs/)
- [December 22 bibliography](docs/Submission.bib) and [citation locations](docs/SubmissionCitations.tsv)
- [Prime sums and the profile extension](docs/AnalyticDetails.tex)
- [Cubic input, trace normalizations and zero estimates](docs/SourceNotes.tex)

The two mathematical supplements are for reading beside the manuscript.
Use BibTeX with Submission.bib for SourceNotes. The paper, its editorial
review and the Lean project have separate scopes.

The correspondence can also be checked against a local copy of the manuscript.
From this directory, pass the December 22 TeX source to the following command.

```bash
python3 tools/check_manuscript.py /path/to/Quadratic_Twists_Submission_2026-12-22_10-41-37_CST.tex
```

This compares the source hash, the 38 statements, their line ranges, the
verification remark, citation locations and the declaration register. To
check page numbers, supply the article’s compiled `.aux` file as the second
argument. Use `--bib /path/to/Quadratic_Twists_References_2026-12-22_10-41-37_CST.bib` to check the local bibliography as well. The test checks file identity and the registers. Interpreting the Lean statements still requires mathematical judgment.

The original single-file distribution, recovery reports, proof notes and
build logs document earlier stages. Use [Status.md](docs/Status.md) and
[Final.tsv](docs/Final.tsv) for current scope and declarations.
