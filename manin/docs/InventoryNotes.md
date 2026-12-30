# Inventory scope and verification

[Browse the index](Inventory.md) or filter [Inventory.tsv](../Inventory.tsv). The scope is [arXiv:2612.37749v1](https://arxiv.org/abs/2612.37749v1), including the introduction, all 42 sections and Appendix A. The **number** column is unique in this edition. Import it as text in a spreadsheet. **Page** is the first page of the statement in the [arXiv PDF](https://arxiv.org/pdf/2612.37749v1). **Topic** is a short description for finding a statement. Consult the original for the full hypotheses.

## Counting rules

The source uses a shared counter for seven environments. There are 11 numbered theorems, 22 propositions, 35 lemmas and 18 corollaries. We also include 3 definitions, 6 examples and 7 remarks so the number sequence has no gaps.

* The additional [Theorem (V₀)](https://arxiv.org/pdf/2612.37749v1#page=85) is a hand-set heading with a notation anchor. Its key is V0. Its statement begins at line 5123, immediately after the anchor. The paper deduces it via Lemma A.1. See the [source audit](Sources.md).
* [Theorem 42.1](https://arxiv.org/pdf/2612.37749v1#page=156) is numbered and attributed to Strauch and Tschinkel. Including it in the register makes no claim of originality or formalization. Strauch’s unnumbered theorem on the following page is outside the count. Display equations, labels for prose, the condition (LC), numbered proof steps and references to results in other publications are outside the count.
* Remarks 14.5 and 39.2 have no TeX label, recorded as a dash. Corollary 30.3 has the label `prop:censordom`. Its environment determines its type.
* The inclusive TeX lines span each environment, through the closing line, including its newline. The digest covers these exact UTF-8 bytes with no normalization. Theorem (V₀) uses lines 5123–5134. Separate proof environments are outside these ranges.

## Evidence

The source extraction and [PDF](https://arxiv.org/pdf/2612.37749v1) heading check agreed on all 103 entries. An independent check using temporary labels and pdfLaTeX in draft mode agreed on all 102 automatically numbered items. Full local PDF rendering encountered a missing bitmap font. Local draft pages differed for Lemma 9.1 and Theorem 18.1. The original PDF has these on pages 45 and 87 respectively. The original also resolves repeated heading-shaped references, for example the second mention of Lemma 9.1 on page 47.

| File | SHA-256 |
|---|---|
| [arXiv source archive](https://arxiv.org/src/2612.37749v1) | `4c91fb0e10a68cf689e1f5573f448f5c73739c943263d3a0902ed5ddf088fdaa` |
| Manin-tori.tex | `40d7d4a1e57359762532806fe6b1cf32b20e38446965fe6b3e9da9a8bb09afc3` |
| [arXiv PDF](https://arxiv.org/pdf/2612.37749v1) | `a065af90ce2dde115545d57e4236c727739cc7a6c43778edf806f1ac49193c6a` |

## Reproduce

Run `python3 inventory.py` from the package root to check counts, identifier uniqueness, ordering, coverage and consistency with the human-readable index. After editing topic descriptions, regenerate that index with `python3 inventory.py --render`.

For the independent source comparison, extract the original Manin-tori.tex from the archive and supply its path with `--tex`. The optional `--pages` check searches the registered page for each printed heading. It expects UTF-8 text separated by a form feed between pages. Different PDF extractors may render mathematical symbols differently. This run used PDFKit on macOS.

```sh
swift tools/PdfPages.swift ../../reference/2612.37749v1.pdf > ../../reference/pages.txt
python3 inventory.py --tex ../../reference/Manin-tori.tex --pages ../../reference/pages.txt
```

The local reference files are outside the Git repository. The register is specific to v1. Before changing editions, compare statement digests and renumbering with a fresh extraction.
