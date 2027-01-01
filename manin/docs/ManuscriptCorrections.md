# Manuscript corrections and source questions

This register concerns [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX line numbers refer to the pinned v1 source identified in [InventoryNotes](InventoryNotes.md). It records proposed manuscript changes, not completed proofs. “Independently checked” means the point was checked against v1 for this project; “audit reported” means it comes from the [independent semantic audit](IndependentSemanticAudit.md) or [literature applicability audit](LiteratureApplicabilityAudit.md) and still needs the stated verification. Lean and register status is tracked separately in [Dependencies.tsv](../Dependencies.tsv).

## Confirmed correction

### MC-01 · Exclude a zero-dimensional open orbit from Theorem 1

- **Location:** v1 TeX lines 241–256 (cases), 269–290 (Picard rank and slice), 313–331 (count and Theorem 1); [Theorem 1](https://arxiv.org/pdf/2612.37749v1#page=2).
- **Evidence and status:** Independently checked, also A-6/F-5 in the semantic audit. In case (H), take a nontrivial simply connected semisimple group and (H=G). The stated hypotheses admit (U=H\backslash G=\operatorname{Spec}F), with (H) connected reductive and ([H,H]=G) spherical on a point. Then (X) is a point, (b=\operatorname{rk}\operatorname{Pic}(X)=0), the slice (\kappa(t)=1) is empty, while (N(B)=1) for sufficiently large (B). The right side of the claimed asymptotic has zero leading coefficient. The trivial group gives analogous edge cases in (S) and, if the trivial group is admitted as semisimple, (G).
- **Proposed manuscript action:** Add “\(\dim U>0\)” to the common hypotheses before Theorem 1 and carry it into Theorem 2. The formalization separately assumes positive Picard rank; check its relationship to this dimension condition in each case before using it as a substitute.
- **Formalization:** Yes. The open `geometry` row already requires rank at least one, so the manuscript should state the restriction used by the formalization.

## Citation and applicability gaps requiring verification

These entries do **not** assert that the mathematical conclusions are false. The proposed wording makes the cited hypothesis or missing comparison explicit.

### MC-02 · Brion's Bott–Samelson results need the split-group passage

- **Location:** v1 TeX lines 3653–3665 and 3684–3700, [Corollary 12.1](https://arxiv.org/pdf/2612.37749v1#page=60).
- **Evidence and status:** The [second iPad source audit](IpadSourceAuditII.md#mc-02--corollary-121-pp-5961) checked [Brion's author preprint, Propositions 2.2.1 and 2.2.6–2.2.7](https://arxiv.org/pdf/math/0410240v1#page=26) against v1. Brion's cited model is over the complex numbers; v1 uses a split group over (F) and a partial flag. V1 already gives the quotient tower and the adjunction induction on pp. 60–61. The typeset Brion chapter was not inspected.
- **Proposed manuscript action:** Explain the split-field (\mathbf P^1)-bundle, boundary and Picard-basis passage and the full-to-partial-flag cell comparison for a minimal representative. Retain v1's existing adjunction induction rather than requesting a second proof of it.
- **Formalization:** Yes; `schubert-geometry` and `schubert-coefficient-model` remain open.

### MC-03 · Explain equivariance of the relative-cell resolution

- **Location:** v1 TeX lines 3733–3748, [Corollary 12.2](https://arxiv.org/pdf/2612.37749v1#page=61).
- **Evidence and status:** The [second iPad source audit](IpadSourceAuditII.md#mc-03--corollary-122-p-61) checked [Bierstone–Milman, Theorem 1.1](https://ems.press/content/serial-article-files/41043#page=3) in the 2008 journal edition. Smooth functoriality supplies the equivariant action lift; the common refinement and boundary comparison require further arguments. This is a source applicability check, not a Lean proof.
- **Proposed manuscript action:** Apply functoriality to the smooth action and projection maps, identify the open cell over which the resolution is unchanged, and explain the diagonal-closure common refinement. Separate its exceptional divisors from the full boundary when comparing critical coefficients.
- **Formalization:** Yes; `schubert-relative-geometry` is open.

### MC-04 · Supply uniform presentation data for the point-count bound

- **Location:** v1 TeX lines 1424–1437, [Lemma 3.2](https://arxiv.org/pdf/2612.37749v1#page=24).
- **Evidence and status:** The [second iPad source audit](IpadSourceAuditII.md#mc-04--lemma-32-steps-34-pp-2324) checked [Lang–Weil, Theorem 1 and Lemma 1](https://archive.org/download/sim_american-journal-of-mathematics_1954_76/sim_american-journal-of-mathematics_1954_76.pdf#page=823) and [Ghorpade–Lachaud, corrected Theorem 11.1](https://arxiv.org/pdf/0808.2169v1#page=35). Lang–Weil already gives uniform constants from ambient dimension, degree and dimension. Ghorpade–Lachaud's displayed explicit constant additionally uses bounded defining equations. The original 2002 printing was not inspected.
- **Proposed manuscript action:** Cite Lang–Weil Theorem 1 and Lemma 1 and specify degree bounds by dimension for the deleted cycles under twists. If retaining the explicit Ghorpade–Lachaud constant, add bounded scheme-theoretic presentations after spreading out.
- **Formalization:** Yes; the uniform local estimate is an open application input.

### MC-05 · Cite the closed-subgroup/Lie-subalgebra correspondence at its full scope

- **Location:** v1 TeX lines 1967–1970, [§5](https://arxiv.org/pdf/2612.37749v1#page=33).
- **Evidence and status:** The [second iPad source audit](IpadSourceAuditII.md#mc-05--5-p-33) checked [Shalika–Tschinkel §2.11](https://arxiv.org/pdf/1501.02399v1#page=10) and [Milne, Algebraic Groups, Corollary 14.7 and §14d](https://www.jmilne.org/math/Books/iAG2022.pdf#page=300). The inspected Shalika–Tschinkel passages give exponential coordinates but do not state both directions for every closed algebraic subgroup. Milne supplies the characteristic-zero correspondence. The typeset Shalika–Tschinkel article was not inspected.
- **Proposed manuscript action:** Supplement the citation with Milne's results for all closed algebraic subgroups and their Lie subalgebras, or give the exponential/logarithm and finite Baker–Campbell–Hausdorff argument. State explicitly that the claim concerns algebraic subgroups.
- **Formalization:** Yes; the subgroup identification is needed in the §5 application.

### MC-06 · Specify the normalization used with Kaletha in §13

- **Location:** v1 TeX lines 1157–1169 (self-dual measures), 1191–1210 (\(\nu\)), 3975–4045 (Proposition 13.1 and quotient density); [§2](https://arxiv.org/pdf/2612.37749v1#page=20) and [Proposition 13.1](https://arxiv.org/pdf/2612.37749v1#page=66).
- **Evidence and status:** Independently checked as a **literal-convention concern in the cited notes**, not a refutation of their Tamagawa mass theorems. [Kaletha Appendix B](https://www.math.uni-bonn.de/people/kaletha/stfclg.pdf#page=133) constructs local chart measures from self-dual additive measures; [Definition B.0.7 and Example B.0.8](https://www.math.uni-bonn.de/people/kaletha/stfclg.pdf#page=136) also display an explicit discriminant factor and assert unit mass for finite integer rings with the trace character. At a ramified place, the trace-self-dual mass of \(\mathcal O_v\) is instead \(N(\mathfrak d_v)^{-1/2}\). V1 states this latter convention and says the discriminant factor is already included. The [literature audit](LiteratureApplicabilityAudit.md#proposition-131-and-remark-132) gives the conversion to check.
- **Proposed manuscript action:** In §13, say explicitly that the local quotient calculation uses the §2 trace-self-dual measures and hence inserts the global discriminant factor only once. Give the conversion from any unit-volume local convention before invoking Tamagawa masses; keep the character-lattice Lebesgue normalization and the right Haar choice visible.
- **Formalization:** Yes; `hom-measure-normalization` and `hom-right-haar-data` are open. The formalization must establish the actual quotient disintegration rather than assume it.

### MC-07 · Correct the external theorem locators and cross-reference the general (G) dependence

- **Location:** v1 TeX lines 313–331 (disclosure and Theorem 1), 398–445 (Theorem 2), 6337–6368 (use in Lemma 26.2), 7989–8000 (case (G) conclusion); [Theorem 1](https://arxiv.org/pdf/2612.37749v1#page=2).
- **Evidence and status:** The [iPad V₀ source audit](IpadV0SourceAudit.md) and a separate primary-source recheck compared the pinned [Theorem A signature](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L293), [solution body](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Main.lean#L44-L65), and v1 Appendix A. The empty-divisor, degree-one rational-point specialization matches at statement level, subject to the geometric, height and metric identifications detailed in the report; that application is not proved in this Lean project. [Sutherland's report](https://math.mit.edu/~drew/vojta/) reports passing checks for the pinned external revision; this project did not rerun them or audit the transitive proof dependencies. V1 uses \((V_0)\ in Lemma 26.2 and general (G), while (S), (H), compact (G), and Example 36.1 have separate routes.
- **Proposed manuscript action:** Retain the existing pre-Theorem-1 disclosure of the conditional general (G) route; optionally cross-reference it near Theorem 2. In Appendix A, correct the external challenge signature locator from lines 252–262 to **282–292** and the counting-model locator from 161–183 to **182–204** (field and discriminant: 163–175). State the rational-point specialization and its metric identifications explicitly near Lemma A.1.
- **Formalization:** Yes; `v0` is open. The case-specific dependency graph must not make (S) or (H) depend on it.

### MC-08 · Distinguish the two constant claims in Theorem 42.1

- **Location:** v1 TeX lines 9542–9563, [Theorem 42.1](https://arxiv.org/pdf/2612.37749v1#page=156).
- **Evidence and status:** The [first iPad source audit](IpadSourceAudit.md#mc-08--theorem-421-pp-156157) distinguished the [short announcement](https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/1997/0004/0002/MRL-1997-0004-0002-a008.pdf) from the [long author copy](https://math.nyu.edu/~tschinke/papers/yuri/99selecta/selecta.pdf). The [follow-up calculation](IpadConstantSourceAudit.md) and a separate primary-source reading support \(g(0)=\tau_{v1}(-K_Y)\) for the specified anticanonical tensor metric and Chevalley compact subgroups: the toric residue, class-number factors, flag-base Weyl quotient and local density ratios match. This is a comparison derived from [74, Lemma 6.1 (20), §§3 and 8], not a statement of its Theorem 5.6. That theorem proves positivity for its constructed metric; [73, Theorem 1.5] outlines the Peyre identification. The cone factor still requires the factorial conversion \(\alpha_{73}=(r-1)!\alpha_{v1}\). For torus dimension zero, use the flag-base residue directly because intermediate estimates in [74] divide by the torus dimension. No numerical error in v1 has been established.
- **Proposed manuscript action:** Cite positivity and the coefficient identification separately. Add the source-to-v1 residue and measure conversion for the specified metric, with [74, (20), §§3 and 8] as the precise source. State the factorial conversion and handle the zero-dimensional torus by the flag-base calculation.
- **Formalization:** Yes if Theorem 42.1 is formalized; no current Lean statement of it is recorded in the semantic audit.

### MC-09 · Pin the edition behind “StrTor, §1.7”

- **Location:** v1 TeX line 9600, [flag-fiber discussion](https://arxiv.org/pdf/2612.37749v1#page=157).
- **Evidence and status:** The [first iPad audit](IpadSourceAudit.md#mc-09--flag-fibers-p-157), its [follow-up](IpadConstantSourceAudit.md#mc-09--what-can-actually-be-cited), and an independent recheck locate §1.7 in the [long author copy](https://math.nyu.edu/~tschinke/papers/yuri/99selecta/selecta.pdf#page=10), while the [1997 arXiv preprint](https://arxiv.org/pdf/alg-geom/9709010v1) ends its introduction at §1.4. The [short announcement](https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/1997/0004/0002/MRL-1997-0004-0002-a008.pdf) restricts the twist and cites work in preparation. The typeset Selecta edition and Strauch's thesis theorem were not available to these reviewers; catalogue records establish metadata only. Neither inspected remark states the exact flag-fiber hypotheses or the chamber criterion (42.1).
- **Proposed manuscript action:** Pin §1.7 to the long author copy and its page. Attribute only the predicted behavior for restricted twists to the inspected remarks. Keep the precise groups, twists, metric, exceptional set, exponent and positivity conditional on checking the thesis directly; do not infer a conclusion about (42.1) from those remarks.
- **Formalization:** No direct dependency; it affects source traceability.

### MC-10 · Scope of the §4 height-variation lemma

- **Location:** v1 TeX lines 1662–1680 (Lemma on variation), 2352 and 2358 (unipotent use).
- **Evidence and status:** The [second iPad source audit](IpadSourceAuditII.md#mc-10--lemma-41-pp-2728) compared v1's §4 norm-ratio argument with its use in Corollary 6.4. The paragraph introduces (H) and (G), then the result is invoked in unipotent (S). Boundary linearizations and good-place models are present in v1, but the unipotent application is not stated there. This remains an applicability clarification, not a formal proof.
- **Proposed manuscript action:** State the boundary-coordinate norm-ratio argument for right unipotent translations, including compatible integral models outside a finite set and uniform control on the remaining compact local factors.
- **Formalization:** Yes; the group-height ratio remains an application hypothesis.

### MC-12 · State the exact fixed-level mixing input and its bridge to Lemma 31.2

- **Location:** [Lemma 31.2](https://arxiv.org/pdf/2612.37749v1#page=120) and its uses in §§32–34.
- **Evidence and status:** The [third iPad source audit](IpadSourceAuditIII.md) compared v1 with the published [Gorodnik–Maucourant–Oh Theorems 3.22 and 3.27](https://www.numdam.org/item/ASENS_2008_4_41_3_385_0.pdf). It reports that the first clause of Theorem 3.22 supplies the quantitative estimate at a **fixed finite level**, v1's larger compact-type multiplicity estimate supports its Sobolev order, and two square roots yield (q^{-1/16}). It also flags an overbroad classification sentence on source p. 403, bypassed at the distinguished split primes, and a compact-type summation on p. 404 whose sharper printed power is unnecessary here. These source-proof observations are audit reported; the underlying automorphic theorem was not independently reproved.
- **Proposed manuscript action:** Cite the first clause of Theorem 3.22 and Theorem 3.27 with the product compact open fixed once for each class. Explain the two mean-zero slices, active split place, exceptional mass, compact-type multiplicity bound, and two square roots. For higher absolute rank use the split-place local estimate directly; retain the published automorphic rank-one input. Do not state uniformity as the finite level varies. Keep the separate marking, record and initial (21.2) inputs visible in §§32–34.
- **Formalization:** Yes; this is a conditional analytic input, not a completed Lean proof of Lemma 31.2.

### MC-13 · Qualify the zero atom in the torus local expansion

- **Location:** v1 TeX line 2646, [Lemma 8.3](https://arxiv.org/pdf/2612.37749v1#page=43), after the first-contact phase comparison.
- **Evidence and status:** The [fourth iPad source audit](IpadSourceAuditIV.md#a75--rows-and-product) checked the local law against the pinned A75 statements. V1 says “The mass at zero is one by (7.3).” Equation (7.3) gives mass one to the reference integral subset \(T(\mathfrak o_v)\); a full zero fiber may also receive points outside that subset, whose contribution belongs in the stated \(O(q_v^{-3/2})\) error. The audit found no wrong leading coefficient.
- **Proposed manuscript action:** Say that the integral reference subset contributes an exact unit zero atom by (7.3), while any additional zero-fiber mass is absorbed into the local error term.
- **Formalization:** The A75 `UnitaryTorusPresentation` distinguishes the exact reference mass from the full zero fiber. Its geometric local law remains an input to be realized.

### MC-14 · Clarify deletion of zero-weight outcomes in the §30 sample

- **Location:** v1 §30, p. 116, immediately before the finite weighted partition argument for Lemma 30.1.
- **Evidence and status:** Optional editorial clarification from the [§30 applicability audit](IpadEntropySourceAudit.md). Earlier sample weights are nonnegative and may vanish, while this paragraph uses strictly positive weights. The positive-support reduction preserves total mass, observed fiber frequencies and the strict event; the Lean transport is recorded in `entropy-refinement-nonneg`. This is not a reported error in (30.4) or Proposition 30.2.
- **Proposed manuscript action:** Say that zero-weight outcomes are removed from each raw slot, including its identical auxiliary copies, before applying the finite partition lemma. Keep all positive-weight collisions and their original weights; no renormalization is needed.
- **Formalization:** The finite positive-support transport is checked. The record comparison and application to the full arithmetic sample remain open.

### MC-15 · Specify the local Brauer evaluation and full exactness sources for Lemma 13.3

- **Location:** v1 Lemma 13.3, equations (13.6)–(13.7), pp. 67–68.
- **Evidence and status:** The [iPad orbit source audit](IpadHomOrbitSourceAudit.md) and a separate primary-source reviewer checked the published Colliot-Thélène–Xu article. Proposition 2.9 and diagram (2.4), p. 317, identify individual local Brauer evaluations with connecting maps of transporter torsor fibers. Theorem 3.1, p. 319, states the full exactness for all finitely supported local H¹ families required by the conditional Lean pairing. Theorems 3.2(ii) and 3.3 address adelic support and rational orbit lifting. No sign or coefficient error in (13.6) was found. The stabilizer mass formula (13.7) still requires the separate nonreductive reduction and measure comparison described in the audit.
- **Proposed manuscript action:** Cite Proposition 2.9, (2.4), and Theorem 3.1 at the corresponding phase and exactness steps. Keep the support and mass arguments separate, and specify the trace-self-dual measure convention when applying the reductive mass source.
- **Formalization:** `hom-brauer-orbits` remains open. `HomOrbitFourier` proves only the conditional finite orbit identity; the actual Brauer classes, local torsor sequence, integral models and Tamagawa mass are not identified in Lean.

### MC-16 · Explain the connected nonreductive stabilizer mass in (13.7)

- **Location:** v1 Lemma 13.3, (13.7), p. 68, with the stabilizer and measure conventions on pp. 19 and 64–68.
- **Evidence and status:** The [iPad stabilizer-mass source audit](IpadStabilizerMassSourceAudit.md) checked that Rosengarten explicitly states the number-field extension of the reductive Tamagawa formula to connected linear groups through their split unipotent radicals. It also traces the localization-kernel comparison through Borovoi–Daw–Ren Proposition 3.1 and the Picard comparison through Colliot-Thélène–Xu Proposition 2.2. The product-domain measure comparison is an explicit deduction from the cited conventions, not a theorem quoted verbatim from those sources. The audit supports the numerical formula and finds no discriminant or orbit-coefficient correction.
- **Proposed manuscript action:** After (13.7), cite the connected-linear number-field extension, the localization and Picard comparisons, and state that the integral character lattices and log-kernel measures agree under the unipotent quotient. Explain that the split-unipotent fibers have mass one and that the trace-self-dual convention on p. 19 incorporates the discriminant once.
- **Formalization:** Yes; `hom-orbit-mass` remains open. `HomOrbitFourier` assumes the numerical endpoint and does not identify the actual stabilizer, Tamagawa volume, kernel or Picard group.

### MC-17 · Clarify the unnormalized local contact replacement

- **Location:** v1 §20, (20.1)–(20.3), pp. 94–95, and the §35 product replacement, pp. 130–131.
- **Evidence and status:** The [iPad contact-variation audit](IpadContactVariationAudit.md) checked the local exponents and A93's mass-variation algebra against v1. The reference integral mass is (k_p=1+O(p^{-2})); replacing type masses by (k_p/p) and discarding the omitted block changes the unnormalized total mass. The comparison uses the same conditional law on each retained tag, including the integral tag. The audit finds no wrong leading coefficient or exponent.
- **Proposed manuscript action:** State explicitly that the local replacement is of unnormalized masses with the retained conditional laws fixed. Distinguish the exact integral mass from the unit reference coefficient, and explain how the omitted mass and conditional coset distributions are accounted for when the finite replacement is passed to the restricted product.
- **Formalization:** A93 proves a conditional finite local variation bound, while A94 on the arithmetic branch proves a conditional finite-prime replacement bound. The actual local measures, box estimate and product limit remain open.

## Open mathematical questions

### MC-18 · State the normalized bump mean in Proposition 15.1

- **Location:** v1 §15, p. 76, in the passage from the period sum (15.1) to the comparison mean (4.4).
- **Evidence and status:** The [iPad homogeneous-application audit](IpadHomApplicationAudit.md) distinguishes the integral of the periodized bump over the quotient from a pointwise period identity. For a normalized nonnegative compactly supported bump, unfolding gives mean one; this and the index-one calculation are separate inputs to the conditional complex-test comparison. The audit found no numerical error in v1. This is an explanatory recommendation.
- **Proposed manuscript action:** State explicitly that the normalized quantity is the **mean** of the periodized bump, obtained by unfolding its total integral. Keep the proof of the actual unfolding identity (15.1), the real period limit and the index-one identification separate.
- **Formalization:** `hom-bump-mean`, `hom-unfold-application`, and `hom-index-one` remain open. The complex-test reduction assumes these application inputs.


### MC-11 · State the fixed-system root-product argument

- **Location:** v1 TeX lines 7312–7320, [Lemma 31.2](https://arxiv.org/pdf/2612.37749v1#page=120).
- **Evidence and status:** The [iPad source audit](IpadSourceAudit.md#mc-11--lemma-312-pp-120121) identified, and an independent primary-source check confirmed, that [Oh defines maximality by coefficientwise domination of root sums](https://bpb-us-w2.wpmucdn.com/campuspress.yale.edu/dist/5/5177/files/2025/11/mat.pdf#page=4). The fixed system used in [Gorodnik–Maucourant–Oh §3.1](https://www.numdam.org/item/10.24033/asens.2071.pdf#page=12) therefore dominates the singleton highest-root system. On a nonzero dominant integral Cartan parameter, the highest root has positive integral valuation, so the actual product is at least \(q\). This resolves the root-system step, not the full Sobolev and mixing argument of Lemma 31.2. The manuscript's membership wording is misleading.
- **Proposed manuscript action:** Replace “the highest root can be used in the strongly orthogonal system” with the coefficient-domination argument for the *fixed* maximal system, then retain the separate transitivity, spectral and cusp-smoothing hypotheses needed for the uniform estimate.
- **Formalization:** Yes; the root-product argument and the rest of Lemma 31.2 are not yet Lean-proved in this project. The [third iPad audit](IpadSourceAuditIII.md) records the remaining quantitative-mixing application separately in MC-12.

## Maintenance

Move an entry to “resolved” only after the manuscript wording or citation is changed and the supporting source has been checked at the cited edition. A register or Lean change alone does not resolve a manuscript issue. Record a new v1 line or numbered result, a concrete counterexample or source passage, and the effect on the formalization for every added entry.
