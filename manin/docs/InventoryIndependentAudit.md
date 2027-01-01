# Independent inventory audit of arXiv:2612.37749v1

The [register](../Inventory.tsv) and [index](Inventory.md) at commit `60250623` each contain **all 103 statements in source order**. I found no missing, extra, duplicated or incorrectly indexed entries. All 103 statement hashes matched. The two files use identical topic descriptions, which I reviewed as finding aids.

The [manuscript](https://arxiv.org/pdf/2612.37749v1) has **86 automatically numbered results** comprising 11 theorems, 22 propositions, 35 lemmas and 18 corollaries. Theorem (V₀) brings the result count to **87**. Three definitions, six examples and seven remarks account for the remaining 16 entries. The index totals agree for the introduction, each of Parts I–VI and Appendix A.

## Independent checks

- I read `Manin-tori.tex` directly from the [v1 archive](https://arxiv.org/src/2612.37749v1). Its bytes matched both `reference/Manin-tori.tex` and `.tools/Paper.txt`. The TeX SHA-256 was `40d7d4a1e57359762532806fe6b1cf32b20e38446965fe6b3e9da9a8bb09afc3`.
- I reconstructed the sequence before comparing it with the inventories. Lines 17–25 declare seven environments sharing the subsection counter. Lines 236–239 use Arabic numerals in the introduction. Line 735 restores section-relative numbering. I counted each opening in order, resetting at each of the 42 numbered sections and at Appendix A (lines 10127–10129). The 102 openings had 102 matching closings.
- I matched each statement label, inclusive line span and SHA-256 against the TSV. The digest covers the original UTF-8 bytes through the final newline. I checked the numbers, kinds, part placement, line spans, PDF link targets and topic text against the Markdown index.
- I extracted all 172 PDF pages with [PdfPages.swift](../tools/PdfPages.swift) and checked the printed headings in manuscript order, allowing for PDFKit spacing differences. The PDF SHA-256 was `a065af90ce2dde115545d57e4236c727739cc7a6c43778edf806f1ac49193c6a`. I also checked the headings against the local `reference/pages.txt`. For instance, Lemma 9.1 begins on page 45. Page 47 cites it in the proof of Proposition 9.2.

## Entries that need special handling

- Theorem (V₀) in Section 18 uses the notation anchor at line 5122 and a hand-set heading at line 5123. Its statement ends at line 5134. The TSV key `V0` and label `nt:heightineq` match this convention. Lemma A.1 gives the reduction in the appendix.
- Remarks 14.5 and 39.2 have no statement labels. Both use a dash in the TSV. Corollary 30.3 opens with `\begin{coro}\label{prop:censordom}` on line 7121. The environment determines its kind.
- Theorem 42.1 credits Strauch and Tschinkel in the numbered heading at line 9542. The separate heading for Strauch’s theorem at line 9592 has no number. The inventory includes the former.

## Statement locations

Each row gives the first PDF page, inclusive lines in `Manin-tori.tex`, source label and matching line numbers in `Inventory.tsv` and `docs/Inventory.md` at the audited commit. A dash indicates an unlabeled statement.

| Statement | PDF | TeX | Label | TSV | Markdown |
|---|---:|---:|---|---:|---:|
| Theorem 1 | 2 | 324–331 | `thm:main` | 2 | 23 |
| Theorem 2 | 4 | 405–445 | `thm:equi` | 3 | 24 |
| Proposition 1.1 | 13 | 787–817 | `prop:pic` | 4 | 30 |
| Lemma 1.2 | 16 | 979–987 | `lemm:big` | 5 | 31 |
| Lemma 1.3 | 18 | 1071–1081 | `lemm:support` | 6 | 32 |
| Remark 1.4 | 19 | 1141–1148 | `rem:characters` | 7 | 33 |
| Lemma 2.1 | 21 | 1256–1268 | `lemm:brauersum` | 8 | 34 |
| Proposition 3.1 | 21 | 1286–1305 | `prop:volume` | 9 | 35 |
| Lemma 3.2 | 22 | 1345–1360 | `lemm:local` | 10 | 36 |
| Lemma 3.3 | 24 | 1470–1497 | `lemm:ideals` | 11 | 37 |
| Corollary 3.4 | 26 | 1591–1601 | `coro:delete` | 12 | 38 |
| Lemma 4.1 | 27 | 1661–1669 | `lemm:variation` | 13 | 39 |
| Lemma 4.2 | 29 | 1747–1763 | `lemm:boxupper` | 14 | 40 |
| Proposition 4.3 | 29 | 1778–1799 | `prop:criterion` | 15 | 41 |
| Lemma 5.1 | 33 | 2011–2028 | `lemm:contraction` | 16 | 47 |
| Proposition 6.1 | 35 | 2093–2132 | `prop:average` | 17 | 48 |
| Lemma 6.2 | 37 | 2263–2274 | `lemm:tube` | 18 | 49 |
| Lemma 6.3 | 38 | 2285–2292 | `lemm:shell` | 19 | 50 |
| Corollary 6.4 | 38 | 2315–2329 | `coro:nilmean` | 20 | 51 |
| Lemma 7.1 | 41 | 2478–2486 | `lemm:normmass` | 21 | 52 |
| Lemma 8.1 | 41 | 2517–2525 | `lemm:unitary` | 22 | 53 |
| Lemma 8.2 | 42 | 2545–2561 | `lemm:detect` | 23 | 54 |
| Lemma 8.3 | 43 | 2611–2626 | `lemm:torusbox` | 24 | 55 |
| Proposition 8.4 | 44 | 2666–2681 | `prop:torus` | 25 | 56 |
| Corollary 8.5 | 45 | 2731–2736 | `coro:toric` | 26 | 57 |
| Lemma 9.1 | 45 | 2785–2793 | `lemm:relativepole` | 27 | 58 |
| Proposition 9.2 | 47 | 2877–2887 | `prop:soltube` | 28 | 59 |
| Example 9.3 | 50 | 3071–3132 | `exam:bit` | 29 | 60 |
| Example 9.4 | 51 | 3134–3207 | `exam:unitary` | 30 | 61 |
| Theorem 10.1 | 53 | 3241–3258 | `thm:big` | 31 | 67 |
| Proposition 11.1 | 56 | 3408–3422 | `prop:fibervolume` | 32 | 68 |
| Proposition 11.2 | 57 | 3475–3480 | `prop:fiberrational` | 33 | 69 |
| Corollary 12.1 | 60 | 3628–3648 | `coro:schubert` | 34 | 70 |
| Corollary 12.2 | 61 | 3721–3731 | `coro:relative` | 35 | 71 |
| Proposition 13.1 | 66 | 3980–3992 | `prop:unfold` | 36 | 77 |
| Remark 13.2 | 67 | 4066–4076 | `rem:cover` | 37 | 78 |
| Lemma 13.3 | 67 | 4081–4089 | `lemm:orbits` | 38 | 79 |
| Lemma 14.1 | 69 | 4184–4198 | `lemm:lines` | 39 | 80 |
| Lemma 14.2 | 70 | 4242–4254 | `lemm:comparison` | 40 | 81 |
| Lemma 14.3 | 70 | 4276–4306 | `lemm:GOlevel` | 41 | 82 |
| Theorem 14.4 | 72 | 4357–4373 | `thm:period` | 42 | 83 |
| Remark 14.5 | 75 | 4543–4549 | — | 43 | 84 |
| Corollary 14.6 | 75 | 4553–4569 | `coro:mean` | 44 | 85 |
| Proposition 15.1 | 76 | 4600–4605 | `prop:openperiod` | 45 | 86 |
| Theorem 16.1 | 77 | 4677–4686 | `thm:upper` | 46 | 87 |
| Proposition 17.1 | 83 | 5023–5036 | `prop:exceptional` | 47 | 88 |
| Corollary 17.2 | 84 | 5072–5078 | `coro:saturated` | 48 | 89 |
| Theorem (V₀) | 85 | 5123–5134 | `nt:heightineq` | 49 | 95 |
| Theorem 18.1 | 87 | 5217–5232 | `thm:cone` | 50 | 96 |
| Corollary 18.2 | 89 | 5363–5367 | `coro:two-sided` | 51 | 97 |
| Remark 18.3 | 89 | 5376–5387 | `rem:conecompute` | 52 | 98 |
| Corollary 18.4 | 89 | 5389–5408 | `coro:standard` | 53 | 99 |
| Lemma 19.1 | 91 | 5477–5497 | `lemm:scalar` | 54 | 100 |
| Lemma 19.2 | 92 | 5563–5616 | `lemm:marks` | 55 | 101 |
| Lemma 20.1 | 96 | 5777–5786 | `lemm:reschar` | 56 | 102 |
| Definition 21.1 | 96 | 5802–5826 | `defn:box` | 57 | 103 |
| Definition 21.2 | 97 | 5854–5862 | `defn:depth` | 58 | 104 |
| Theorem 21.3 | 97 | 5875–5889 | `thm:framecriterion` | 59 | 105 |
| Corollary 21.4 | 97 | 5899–5907 | `coro:compact` | 60 | 106 |
| Lemma 22.1 | 98 | 5956–5964 | `lemm:liecompare` | 61 | 107 |
| Theorem 23.1 | 100 | 6027–6044 | `thm:avg` | 62 | 108 |
| Lemma 23.2 | 100 | 6050–6061 | `lemm:atom` | 63 | 109 |
| Lemma 24.1 | 101 | 6129–6137 | `lemm:two` | 64 | 110 |
| Lemma 24.2 | 102 | 6149–6160 | `lemm:progression` | 65 | 111 |
| Lemma 25.1 | 102 | 6206–6210 | `lemm:tangap` | 66 | 112 |
| Proposition 25.2 | 103 | 6232–6254 | `prop:tangent` | 67 | 113 |
| Lemma 26.1 | 104 | 6305–6312 | `lemm:resolution` | 68 | 114 |
| Lemma 26.2 | 105 | 6337–6347 | `lemm:finite-data` | 69 | 115 |
| Proposition 26.3 | 105 | 6370–6375 | `prop:lowdim` | 70 | 116 |
| Proposition 27.1 | 106 | 6404–6415 | `prop:initialdepth` | 71 | 117 |
| Definition 28.1 | 108 | 6565–6569 | `defn:regular` | 72 | 118 |
| Theorem 28.2 | 109 | 6571–6588 | `thm:whole` | 73 | 119 |
| Corollary 28.3 | 111 | 6706–6716 | `coro:blockescape` | 74 | 120 |
| Proposition 29.1 | 112 | 6773–6790 | `prop:genflat` | 75 | 121 |
| Lemma 30.1 | 116 | 7026–7035 | `lemm:refine` | 76 | 122 |
| Proposition 30.2 | 117 | 7061–7068 | `prop:refinement` | 77 | 123 |
| Corollary 30.3 | 118 | 7121–7132 | `prop:censordom` | 78 | 124 |
| Lemma 31.1 | 118 | 7155–7169 | `lemm:reduction` | 79 | 125 |
| Lemma 31.2 | 120 | 7245–7270 | `lemm:genhecke` | 80 | 126 |
| Proposition 32.1 | 122 | 7412–7430 | `prop:last` | 81 | 127 |
| Corollary 32.2 | 124 | 7548–7563 | `coro:cutoff` | 82 | 128 |
| Remark 32.3 | 125 | 7569–7629 | `rem:lastweights` | 83 | 129 |
| Theorem 33.1 | 126 | 7673–7684 | `thm:subboost` | 84 | 130 |
| Lemma 33.2 | 127 | 7724–7733 | `lemm:joint` | 85 | 131 |
| Proposition 34.1 | 129 | 7825–7833 | `prop:frames` | 86 | 132 |
| Proposition 35.1 | 130 | 7898–7908 | `prop:mix` | 87 | 133 |
| Remark 35.2 | 132 | 8002–8023 | `rem:adelic` | 88 | 134 |
| Example 36.1 | 135 | 8163–8264 | `exam:pgl2` | 89 | 140 |
| Proposition 36.2 | 136 | 8270–8276 | `prop:rankone` | 90 | 141 |
| Corollary 37.1 | 139 | 8449–8478 | `coro:block` | 91 | 142 |
| Example 37.2 | 141 | 8586–8597 | `exam:quadric` | 92 | 143 |
| Example 37.3 | 142 | 8599–8662 | `exam:incidence` | 93 | 144 |
| Example 37.4 | 143 | 8664–8735 | `exam:blowup` | 94 | 145 |
| Lemma 38.1 | 144 | 8747–8760 | `lemm:moving` | 95 | 146 |
| Corollary 38.2 | 145 | 8795–8804 | `coro:ternary` | 96 | 147 |
| Corollary 39.1 | 147 | 8959–8970 | `coro:planes` | 97 | 148 |
| Remark 39.2 | 149 | 9098–9111 | — | 98 | 149 |
| Corollary 40.1 | 151 | 9171–9175 | `coro:affineplane` | 99 | 150 |
| Corollary 41.1 | 154 | 9385–9398 | `coro:cells` | 100 | 151 |
| Theorem 42.1 | 156 | 9542–9551 | `thm:toricbundle` | 101 | 152 |
| Proposition 42.2 | 160 | 9742–9753 | `prop:bundles` | 102 | 153 |
| Proposition 42.3 | 163 | 9981–9991 | `prop:ordered` | 103 | 154 |
| Lemma A.1 | 166 | 10171–10176 | `lemm:heightcomparison` | 104 | 160 |
