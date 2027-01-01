# Manuscript correction docket I · MC-01 through MC-09

[Issue 30](https://github.com/rtakloo/formalization/issues/30) · [Bootstrap docket at 8247eca663041761570d7f9622bed5786162594b](https://github.com/rtakloo/formalization/blob/8247eca663041761570d7f9622bed5786162594b/manin/docs/ManuscriptCorrections.md) · [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). Page numbers refer to the texts inspected. Bracketed numbers follow v1.

## Revision order

1. **Correct MC-01 and the two source ranges in MC-07.** Only MC-01 changes the scope of a main theorem. Both docket links to Theorem 1 should point to [p. 2](https://arxiv.org/pdf/2612.37749v1#page=2). Page 8 is contents.
2. **Verify or qualify MC-09 and separate the two claims in MC-08.** These concern different fibers. The accessible remarks do not establish the exact thesis claim.
3. **Add the short application arguments in MC-03, MC-02, MC-04 and MC-05.** No false conclusion was identified there. Cross-reference the existing measure and dependency discussions for MC-06 and MC-07.

## MC-01 · Confirmed scope error

V1 pp. 1–2, (H), (2)–(3), allow $H=G=\mathrm{SL}_2$ over the number field. The stabilizer is connected reductive, its derived group is $G$ and the quotient point is spherical. Take $X=U=\operatorname{Spec} F$. Then $b=0$, $\kappa=0$, the slice is empty and $N(B)=1$ eventually. The quotient prescription $dt/d\kappa$ degenerates. Even assigning zero volume cannot give (3). The basis beginning with $-K_X$ on p. 3 also fails.

Insert “Assume $\dim U>0$” before defining the slice. Theorem 2 (p. 4) inherits the restriction. A positive-dimensional projective compactification has a nontorsion ample class. The explicit example avoids conventions about trivial groups. The positive-rank geometry input excludes this case but does not supply the missing manuscript hypothesis.

## MC-02 · Clarify both field and group type

V1 pp. 59–61, Corollary 12.1. Brion [16], [math/0410240v1](https://arxiv.org/pdf/math/0410240v1), pp. 2, 8, 24, 26–27, treats complex general linear groups. The partial-flag cell comparison appears on p. 8. For a reduced word, Propositions 2.2.1(iii–iv), 2.2.6 and 2.2.7(i) give the tower and cell map, boundary and Picard basis, and canonical identity respectively. The 2005 chapter was unavailable.

Explain the split semisimple version over $F$. Invert the representative and reverse the word to switch coset conventions. Minimality in $W_P\backslash W_G$ excludes Levi inversions, so projection identifies the two cells in split root coordinates. In the tower each $B\backslash P_i$ is a split projective line. Its identity section adds a relative parameter to the pulled-back boundary and a degree-one class to the integral Picard basis. Keep the full-flag map for $\rho$ and v1's existing adjunction induction. The split geometry and coefficient identification remain formalization inputs.

## MC-03 · Clarify equivariance and comparison

V1 p. 61, Corollary 12.2. Bierstone–Milman [6], [Publ. RIMS 44 (2008), pp. 610–611](https://ems.press/content/serial-article-files/41043#page=3), Theorem 1.1(1–3), gives resolution in characteristic zero, unchanged over the regular locus, functorial for smooth maps and field extensions. Its normal-crossings assertion concerns the exceptional divisor.

For the smooth unipotent cell group $N$, projection and action on $X_\varsigma\times N$ are smooth since the shear $(x,n)\mapsto(xn,n)$ is invertible. Apply functoriality to both maps. The action laws agree on the preserved dense cell and extend by separatedness. Over a splitting field resolve the reduced diagonal-cell closure in the fiber product with the Bott–Samelson model. For each projection $f$ compare $K+tL$ by pullback plus the relative canonical divisor. At the effective threshold strict transforms retain their coefficients and exceptional primes gain positive discrepancy. This last comparison uses smooth models and the effective boundary expansion. Theorem 10.1 (p. 53) needs no full-boundary normal-crossings assertion here. The relative model and critical valuation comparison remain to be formalized.

## MC-04 · Narrow the request for equations

V1 Lemma 3.2, pp. 23–24, already uses a linear Segre action and spreads degree data. It asks for a common constant. For a geometrically integral projective closure in $\mathbf P^N$ of degree $d$ and dimension $r$, Lang–Weil [48], [AJM 76 (1954), Theorem 1, p. 819 and Lemma 1, p. 820](https://archive.org/download/sim_american-journal-of-mathematics_1954_76/sim_american-journal-of-mathematics_1954_76.pdf#page=823), gives error at most
$(d-1)(d-2)q^{r-1/2}+A(N,d,r)q^{r-1}$ about $q^r$ and an upper bound $A_1(N,d,t)q^t$ for rational positive cycles of dimension $t$.

Cite both. After excluding bad reduction, count the rational geometrically integral component closures of the permitted twist separately. Group deletions into Frobenius-stable cycles by dimension $t<r$ with bounded total degree in each. Linear twists preserve geometric degrees. At $r=0$ the closure is a rational point and the dense open is everything.

Ghorpade–Lachaud [32], [corrected 0808.2169v1](https://arxiv.org/pdf/0808.2169v1), pp. 5, 17, 35, Theorem 11.1, centers at $1+\cdots+q^r$ with geometric remainder constant $C_+$. The explicit bound $9\cdot2^m(m\delta+3)^{N+1}$ uses $m$ scheme-defining homogeneous forms of degrees at most $\delta$. For that explicit bound add the presentation data. Spread the equations and descend bases of the bounded-degree ideal pieces under twisting. The 2002 printing was not checked. Uniformity for the actual family remains a formalization input.

## MC-05 · Supplement the citation

V1 §5 p. 33. Shalika–Tschinkel [70], [1501.02399v1](https://arxiv.org/pdf/1501.02399v1#page=10), §2.11 pp. 10–11, gives triangular polynomial coordinates and identifies the logarithm of an embedded connected unipotent group with its Lie algebra. This passage does not state the full correspondence. The 2016 Wiley edition was unavailable.

Specify **closed algebraic $F$-subgroups**. In Milne, [Algebraic Groups, corrected 5 October 2021](https://www.jmilne.org/math/Books/iAG2022.pdf), Corollaries 14.7 and 14.15, pp. 282–283, subgroups are unipotent and in characteristic zero connected. Proposition 14.32, p. 289, gives natural exponential coordinates. Proposition 14.36 and Theorem 14.37, p. 291, give the finite BCH law and equivalence. A Lie subalgebra is a closed linear subspace stable under this law and negation. This supplies both directions needed for the lower central series. Their identification in the application remains open.

## MC-06 · Cross-reference existing normalizations

V1 pp. 19–20 and 65–67 already specify trace-self-dual charts, (2.3), lattice-dual Lebesgue measure and right Haar disintegration (13.5). Compare [46], [Lai, Compositio 41 (1980), p. 158](https://www.numdam.org/item/CM_1980__41_2_153_0/), on self-dual additive measures. In [Kaletha's IHÉS 2022 notes](https://www.math.uni-bonn.de/people/kaletha/stfclg.pdf), pp. 132–134, B.0.3 gives mass one for semisimple simply connected groups. Definition B.0.7 (p. 136) displays the discriminant factor. Example B.0.8 (pp. 136–137) assigns unit finite integer-ring volume for the trace character. That literal convention conflicts at ramified places with the self-dual prescription. I could not check [41], the AMS 2025 printing.

Add near (13.5) “Use §2 throughout. From finite unit-volume charts to trace-self-dual charts the factor in dimension $n$ is $N(\mathfrak d_v)^{-n/2}$, hence $|D_F|^{-n/2}$ globally, already included.” Use the dimension difference for a quotient, keeping real Lebesgue and twice planar complex Lebesgue fixed. No v1 numerical change follows. Cross-reference MC-15–16 for the separate stabilizer mass issue. Actual quotient disintegration and right Haar data remain open.

## MC-07 · Correct locators and avoid duplicate exposition

V1 p. 166, [56] at openai/math d8a83e95f2784780115951f4e26343f0de305676. In the [challenge](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L293) replace **252–262 with 282–292** and **161–183 with 182–204** for model, hits and count. Field and discriminant are at 163–175. Line 293 is a placeholder. The [solution](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean#L44-L65) contains a body. [Sutherland's 15 December 2026 report](https://math.mit.edu/~drew/vojta/) records passing checks. I did not rerun them.

Appendix A pp. 166–167 already specializes smooth proper integral data to the smooth projective geometrically integral variety, empty divisor, very ample auxiliary line and degree one. The count vanishes, the exceptional set precedes both Weil heights, and multiplying by $[F:\mathbf Q]$ leaves $\log|D_F|$ absorbable in the constant. The metric comparison is already discussed. The application to the project's heights remains unformalized.

Page 2 immediately before Theorem 1 already discloses the dependency. At most add a cross-reference at Theorem 2 to §18 p. 85, Lemma 26.2 p. 105 and the conclusion pp. 131–132. General (G) uses this external input. (S), (H), compact quotient and Example 36.1 have separate routes (Corollary 21.4 p. 97 and Proposition 36.2 p. 136 for the latter two). Describe the dependence on the external theorem without adding a conjectural hypothesis.

## MC-08 · Separate positivity and coefficient identification

V1 Theorem 42.1 pp. 156–157 already assumes split simply connected semisimple $G$, split torus, smooth projective toric fiber, positive-dimensional total space, arbitrary twist to the torus and a chosen metrization for each big class. [74], [NYU author copy](https://math.nyu.edu/~tschinke/papers/yuri/99selecta/selecta.pdf), Theorem 5.6 pp. 35–36, gives the pole and positive count on the torus subbundle for a constructed metric. Section 1.7 p. 10 sets aside invariant interpretation. [73], [MRL 4 (1997)](https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/1997/0004/0002/MRL-1997-0004-0002-a008.pdf), Theorems 1.4–1.5 pp. 274–275, explicitly asserts the Peyre identification and outlines the argument.

Cite [74] Lemma 6.1 (20) p. 37, Corollary 6.4 p. 41, §§3 and 8 (especially Proposition 8.4 pp. 61–62) alongside the [separate calculation](IpadConstantSourceAudit.md). With the anticanonical tensor lift and Chevalley compacts, the toric residue and flag quotient contribute finite zeta residue powers $n-d$ and $k$ respectively for $n$ rays, torus dimension $d$ and base rank $k$. Their sum is the Picard rank $r$. Identifying $g(0)$ with (2.2) requires the local density and class-number conversions there. For $a=1$ the count divides the Laurent coefficient by $(r-1)!$, so matching the same mass in the split case requires $\alpha_{73}=(r-1)!\alpha_{v1}$. Page 275 does not explicitly define this conversion. Use the flag residue directly for $d=0$ since Lemma 3.5 pp. 19–20 uses $1/d$. No numerical error found. This is a source check, without a fresh derivation or formal proof of the residue calculation.

## MC-09 · Locator resolved, exact thesis claim open

V1 pp. 157–158 actually cites “[74, Section 1.7]”. Use **NYU author copy, printed p. 9 (PDF page 10)** for the flag-fiber sentence. Its [44] p. 78 points to the thesis. The remark says the behavior is as predicted. The explicit restriction on twists comes from [73] p. 275, whose [11] p. 282 is work in preparation. The [1997 preprint](https://arxiv.org/pdf/alg-geom/9709010v1) ends its introduction at §1.4 pp. 6–7. Neither the 1999 Selecta printing nor [71], Bonn dissertation (1997), Bonner Mathematische Schriften 309 (1998), was available for direct verification.

Pending a theorem and page from [71], say “Strauch and Tschinkel report the predicted behavior for flag fibers under restrictions on the twist.” Qualify the displayed dense-open asymptotic. The exact groups, twists, heights, exceptional set, log exponent and positivity remain unchecked. V1 already disclaims transcription of (42.1). Neither remark settles that criterion. No direct formalization dependency was identified.

## Review limits

I compared the pinned docket with the v1 PDF and source passages above using locally retained texts. Three separate readers independently checked MC-01/06/07, MC-02–05 and MC-08–09 respectively, sharing source copies. This review assesses the wording and applicability of citations. It does not certify inaccessible editions, external proofs, or the current state of Lean dependencies. No build was run.
