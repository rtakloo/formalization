# Independent semantic audit

This report compares the numbered results of arXiv:2612.37749v1 with their Lean statements and with the register `Dependencies.tsv`. It separates what Lean proves from what it assumes. A successful build is not treated as evidence that a manuscript theorem is complete.

## Scope and method

- **Source.** The TeX, PDF and source archive match the hashes pinned in `docs/InventoryNotes.md`.
- **Lean.** Branch `manin/2612-37749-bootstrap`. Results 10.1, 12.1 and 12.2 were read at commit `b5ca04e`. Other sections may have been read at the preceding commit `6025062`; the new commit adds only Schubert files and their register rows.
- **No builds.** To keep memory free on this machine we ran no Lake build and no `#print axioms`. Statements about proofs rest on reading the source and on the token search in the mechanical checks below.
- **Edits.** Only this file was changed. Changes to Lean or register files are proposals.

**Who checked what.** The lead auditor and all mathematical readers are separate sessions of Claude Opus 5.6. The mechanical comparison was done by Claude Sonnet 5.6. Each section names its readers. "Single reader" means that one agent made the finding and nobody else confirmed it. "Lead checked" means that the lead reread the cited statement afterwards, knowing the finding. Only the second reading of 10.1, 12.1 and 12.2 was made without sight of the lead's conclusions. All readers are the same model family, so their errors may be correlated.

## Coverage so far

| Results | Section | Readers | State |
|---|---|---|---|
| Theorem 10.1, Corollaries 12.1–12.2 | Bruhat cells | lead and K, separately | complete |
| Theorems 1–2, §§1, 2, 4 | Introduction and §§1, 2, 4 | A, lead checked | complete |
| §§5–6 | §§5–6 | C, lead checked | complete |
| §3 and Lemma 8.1; §§7–8 and Examples 9.3–9.4; Lemma 9.1, Proposition 9.2, §11; §§13–42 | — | B, D–J | in progress, not yet in this report |

## Bruhat cells: Theorem 10.1 and Corollaries 12.1–12.2

**Readers.** The lead (Opus) and auditor K (Opus) read these results separately. K was not shown the lead's conclusions. Found by both: 10.1-a, 10.1-b, 10.1-c, 10.1-d, 10.1-e, 10.1-f, 12.1-a, 12.1-c, 12.1-e, 12.2-a, 12.2-b. Found by K and then checked by the lead: 10.1-h, 10.1-i, 12.2-c, the argument under 10.1-c, and the missing composition in 12.2-b. Found by the lead only: 10.1-g, 12.1-b, 12.1-d. Both readers arrived at 12.2-d from different sides. Propositions 11.1 and 11.2 are treated separately below.

**Manuscript.** Both readers followed the proofs of §§10–12 line by line and found no error beyond the citation points listed here.

### Theorem 10.1: big line bundles on a unipotent group

**Status.** Headline conditional theorem: `Manin.big_counting` ([BigCounting.lean:60](../Manin/BigCounting.lean)). The paper row `big-theorem` is open, correctly. No Lean declaration in this chain mentions a variety, a line bundle, a unipotent group scheme or a Zariski open set.

**Proves.** For abstract groups and data satisfying the hypotheses: finiteness of the height windows on W; positivity of each coefficient c_t = ∏_{j∈I}(ρ_j/ℓ_j) / (a (b−1)!) · ∏_v (I′_{t,v} / ∏_{j∈I} ζ_{j,v}); the product formula for c_t/c; summability over the rational fibers that meet W; and the asymptotic (∑ c_t) B^a (log B)^{b−1}. The exponent a = max κ_j/λ_j, the power b = #I, the factorial, the factor 1/a and the local zeta factor 1 at infinity agree with (10.1) and (11.1).

**Assumes.**

| Class | Hypotheses of `big_counting` |
|---|---|
| Literature | `hz` (pole of each ζ_{F_j}), `hc` (ray class counts, degree ≥ 2) |
| Geometry of X | `hℓ`, `hκ`, `hdel`, `hmetric`, `hm`, `hη`, the pole and point counts inside `ht` |
| The subgroup and quotient | `M`, `M'`, `σ`, `s`, `j`, `π`, `r`, `hr`, `he`, `hsect`, `hπ` |
| Adelic measure and lattice | `d`, `f`, `Δ`, `Γ`, `hd`, `hp`, `hx`, `hfib` |
| Averaging on the quotient | `htrans`, `hlast`, `hR`, `hlev`, `hact`, `hL` |
| Deleted points | `hE`, `hzero`, `hremove` |

**Circularity.** None found in `big_counting`. The intermediate reductions `big_explicit` ([BigExplicit.lean:24](../Manin/BigExplicit.lean)) and `big_arithmetic_count` ([BigArithmeticCount.lean:40](../Manin/BigArithmeticCount.lean)) do take the volume or count limit on each fixed fiber as a hypothesis; `big_counting` discharges it through `big_arithmetic_rational`.

**Findings.**

**10.1-a. The statement has no geometric layer.** *Paper:* Theorem 10.1, p. 53. *Lean:* `Manin.big_counting`; register rows `big-geometric-model`, `big-local-model`, `big-arithmetic-model`.
- *Issue.* `J`, ℓ, κ, `F`, `W`, `M`, `M'` and all local measures are free parameters. W is an arbitrary nonempty set of elements of an abstract group R. Nothing says that ℓ_j and κ_j are the coefficients of L and −K_X, that F_j is the field of constants of D_j, or that `bigA` is the threshold of K_X + aL.
- *Obligation.* Construct the data from (X, N, L, W) and discharge each row of the table above. Until then the theorem should be described as a conditional counting theorem from product data.

**10.1-b. The subgroup M is an input.** *Paper:* "Construction of the quotient", p. 53–54. *Lean:* `big_stabilization` ([BigStabilizer.lean:127](../Manin/BigStabilizer.lean)) is separate from `big_counting` and conditional on the dimension drop `hd` and the descent statement `hdesc`.
- *Issue.* `hdesc` says that an element of O_I invariant under the stabilizer of a stage already lies in that stage. This is the homogeneous-space step of the paper (closed orbits, Rosenlicht Theorem 2, and quotients in characteristic zero). Connectedness of M, the equality O_I = F[M\N] and dim M > 0 are not conclusions of any theorem used by `big_counting`. Neither `big_stabilization` nor `big_sharp_pole` is called by another theorem.
- *Obligation.* Prove `hd` and `hdesc` for stabilizers in a unipotent group over F, prove connectedness, and identify the resulting subgroup with the `M` and `M' v` of `big_counting`.

**10.1-c. The fiber measures are not tied to the ambient heights.** *Paper:* the formula for c_y in Theorem 10.1 and (11.1), p. 56. *Lean:* `big_counting`, hypotheses `d`, `f`, `hH`.
- *Issue.* The coefficient uses I′_{t,v} = (Q t v)(univ), where `f t` only forces `Q t v` to be the measure `db v` weighted by the free vector `b t v`. The ambient vector is `u v`. The sole link between the two families is `hH`, an equality of global heights at rational points. The identity b_{t,v}(m) = u_v(m · σ_Y(t)) is not assumed or proved. Also, `k : Γ ≃ M` is a bare bijection, and nothing relates `z v γ` to the v-component of `i (k γ)`. The normalization dm·dy = dg appears only inside `BigIntegralBase`, for models chosen existentially in `hdel` and `ht`.
- *Why the local factors are undetermined (second reader).* Add a constant δ to one coordinate of `b t v₁` and subtract it from the same coordinate of `b t v₂`, and enlarge each exceptional set to contain v₁ and v₂. The global vector and the other hypotheses are preserved, while I′_{t,v₁} and I′_{t,v₂} change by reciprocal factors.
- *Consequence.* The asymptotic is not affected, since c_t is forced by the count. What is missing is the reading of c_t as the paper's integral ∫_{M(F_v)} H_{L,v}(m σ_Y(y))^{−a} dm_v.
- *Obligation.* In the realization, define `b t v` by this formula, take `k` to be a group isomorphism with z_v(γ) = (k γ)_v, take `db v` to be the local Tamagawa measure on M, and prove `f t` from these.

**10.1-d. The local fiber estimate is assumed for each fiber although a comparison theorem exists.** *Paper:* (10.2) and its use in Proposition 11.1. *Lean:* the field `places` of `BigPlaceData` ([BigArithmeticLaw.lean:40](../Manin/BigArithmeticLaw.lean)), which contains `BigPlaceEstimate` ([BigPlaces.lean:65](../Manin/BigPlaces.lean)); the derivation is `big_local_comparison` ([BigLocal.lean:22](../Manin/BigLocal.lean)), through `big_base_estimate` ([BigBase.lean:135](../Manin/BigBase.lean)).
- *Issue.* `f t` assumes the first-contact expansion on every fiber. The paper derives it from the expansion on N and the integral base. `big_delete_apply` calls `big_local_comparison` and keeps only the bound off the integral base ([BigDeleteApply.lean:112](../Manin/BigDeleteApply.lean)). The ambient and fiber estimates it also returns are discarded, and the same statements are then required in `d` and `f t`. Finiteness at each place (`localLaw` in `f t`) is likewise assumed, although `big_exceptional_of_ratios` transfers it.
- *Obligation.* Derive `BigPlaceEstimate` in `d` and `f t`, and `localLaw` in `f t`, from the cell data and the metric ratios. The cell data must then be available cofinally in S, with the base point equal to the image of σ(t).

**10.1-e. Local models are chosen independently in different hypotheses.** *Paper:* one integral model outside a finite set S. *Lean:* `BigDeleteData` ([BigDeleteApply.lean:17](../Manin/BigDeleteApply.lean)) and `BigSharpPlaces` ([BigSharpApply.lean:24](../Manin/BigSharpApply.lean)).
- *Issue.* `BigDeleteData` chooses its own local subgroup, its own fields `E j` (not required to equal `F j` for critical j) and its own integral base. `BigSharpPlaces` chooses another integral base for `M' v`, with no equation relating its `dg` and `u` to the ambient `dx v` and `u v`. This is logically harmless, since weaker hypotheses give a stronger theorem. It does allow a realization to satisfy the hypotheses with models that are not those of the paper.
- *Obligation.* Construct one integral model and obtain both hypotheses from it.

**10.1-f. Index set of the sum.** *Paper:* the sum runs over y ∈ Y(F) with Mσ_Y(y) ∩ W ≠ ∅ as varieties. *Lean:* `bigProjection M '' W`, the classes that contain a rational point of W.
- *Issue.* The two sets agree because M(F) is Zariski dense in M (M is connected unipotent over an infinite field) and M(F)\N(F) = Y(F), that is H¹(F, M) = 0. The project documentation acknowledges the density, and no declaration proves either fact.
- *Obligation.* Prove the equality in the realization.

**10.1-g. Register edges.** *Lean/register:* `big-theorem` lists `big-application` and the data rows. It reaches `big-counting` only through the data row `big-arithmetic-model`.
- *Issue.* The data row that should supply hypotheses of `big-counting` lists that theorem as its own prerequisite. As a result the closure of `big-counting` shows none of its open realizations, and the headline conditional theorem is not a direct prerequisite of the paper row. `big-fiberrational-application` and `big-fixed-application` are two open rows for the same Proposition 11.2.
- *Proposed change.* List `big-counting` directly in `big-theorem`, remove it from `big-arithmetic-model`, and merge or distinguish the two rows for Proposition 11.2.

**10.1-h. Convergence of each Euler product is not in the conclusion.** *Paper:* Theorem 10.1, where c_y is given by a product over v. *Lean:* `bigConstant` ([BigConstant.lean:18](../Manin/BigConstant.lean)).
- *Issue.* The constant uses Lean's `∏'`, which equals 1 when the product does not converge. `big_counting` asserts convergence only for the ratio I′/I, and positivity does not exclude the default value. Convergence is in fact proved on the way (`BigAngularInput.summable`).
- *Proposed change.* Add the absolute convergence of the product for each t to the conclusion.

**10.1-i. The ambient coefficient is not normalized.** *Lean:* `big_counting`, the coefficient `bigCoefficient … I`.
- *Issue.* No covolume condition links `μ` to the rational points of N. Scaling `dx v₀` at one exceptional place together with `μ` preserves the hypotheses and scales the ambient constant c, so the ratio c_t/c is not yet the paper's c_y/c. The counting constant is unaffected: `hp` and the probability measure `p` give `ν` covolume one.
- *Obligation.* Add covolume one for `μ`, or identify `dx v` with the self-dual measures, wherever the ratio is read as a density for dy.

**Numerical check of the constant (lead, outside Lean).** For X = P¹×P¹ over Q and L = O(1,m), direct counts at B = 4000 divided by the main-term scale gave 4.18606 against a predicted 4.18559 (m = 2) and 3.74151 against 3.74119 (m = 3). The prediction includes the factor 1/a. The second reader's separate count at B = 3000 gave 4.1865 against 4.1856 and 3.7421 against 3.7412. This supports the constant in the paper and in Lean. It is evidence for one family, not a proof.

**Consistency of the hypotheses.** Both readers tested the hypotheses by hand on this example and found no contradiction. No Lean instance was constructed.

**Citation check.** Chambert-Loir–Tschinkel, arXiv math/0005015v2, Theorem 7.4, as printed, omits a factor 1/a from the leading coefficient and is not consistent with its own normalization of τ. The constant should not be imported from there. Rosenlicht 1961, Theorem 2, was not available to us, so its applicability is unverified.

### Corollary 12.1: split Bruhat cells

**Status.** The paper row `schubert-split-application` is open, correctly.

**Proves.** Algebra of the word quotient and its right action; the combinatorial identities for β_j = s_{i_1}⋯s_{i_{j−1}}(α_{i_j}); the root-string calculation of an order of vanishing; transport of a count through a height-preserving bijection. The word quotient, the convention b_d = 1, the zero-based prefix and the boundary sets match the paper. Our conversion of Anderson's conventions (reversed inverses, his λ equal to minus ours) agrees with `schubert_gamma`. Hand computation for the longest words in A₂, B₂ and G₂ gave positive coefficients; for A₂ with λ = ρ the pairs (λ_j, κ_j) are (1,2), (2,3), (1,2).

**Findings.**

**12.1-a. The count is the conclusion of Theorem 10.1, transported.** *Paper:* Corollary 12.1, first display, p. 60. *Lean:* `schubert_count` ([SchubertOpen.lean:32](../Manin/SchubertOpen.lean)).
- *Issue.* Finiteness and the asymptotic on the group are hypotheses, and the theorem moves them to the cell. This is sound, but it contains no counting.
- *Obligation.* Derive the hypothesis from `big_counting` for the actual cell.

**12.1-b. Positivity of the coefficients is not proved.** *Paper:* (12.1) and the last three sentences of the proof. *Lean:* `schubertBeta` ([SchubertRoot.lean:44](../Manin/SchubertRoot.lean)), `schubert_coefficients` ([SchubertOrder.lean:38](../Manin/SchubertOrder.lean)).
- *Issue.* The letters are not required to be simple, nor the word to be reduced. No lemma gives 0 < ⟨ρ, β_j^∨⟩, or 0 < ⟨λ, β_j^∨⟩ for an ample weight. These are `hκ` and `hℓ` of `big_counting`.
- *Obligation.* For a base and a reduced word prove that the β_j are distinct positive roots forming the inversion set of ς⁻¹, and that none lies in the Levi of P when ς is the minimal representative.

**12.1-c. The coefficient formulas are inputs.** *Lean:* `schubert_anderson` ([SchubertAnderson.lean:31](../Manin/SchubertAnderson.lean)); `schubert_coefficients`.
- *Issue.* The hypotheses `hL`, `hA` of `schubert_anderson` are the cited formulas up to reindexing. `schubert_coefficients` instead assumes a transverse local equation and the log-canonical identity ω(∑D_j) = π_B^*L_{−ρ}.
- *Obligation.* Prove the local equation and the log-canonical identity on the constructed variety, or state a precise literature row with the field and word hypotheses. Then give one theorem with J = Fin d, ℓ and κ given by (12.1), and the asymptotic with the constant of Theorem 10.1. At present no theorem contains both.

**12.1-d. No map from the cell to the word model.** *Lean:* `schubertCellEquiv`, `SchubertWord` ([SchubertWord.lean:46](../Manin/SchubertWord.lean)).
- *Issue.* The abstract cell and the abstract word quotient are not related, so the boundary of one is not known to be the boundary of the other. Also, the Lean cell is a subset of P(F)\G(F), while the paper counts in (P\G)(F). These agree for a parabolic P, but this needs a statement and proof.
- *Obligation.* Prove that the product map is an isomorphism over the cell with complement ∪D_j, and identify the two sets of rational points.

**12.1-e. Citation gap in the paper.** *Paper:* Brion, Propositions 2.2.6 and 2.2.7, used for a split group over F.
- *Issue.* As we read the source, these are stated for GL_n over ℂ, and the transversality argument is given at one point. The paper uses them for every split G over a number field with strict normal crossings. The result is true and standard, and normal crossings are not needed for Theorem 10.1. `docs/Big.md` already records this limitation of the citation.
- *Proposed change.* Cite a source for general split groups, or add the short inductive argument from the tower of P¹-bundles.

### Corollary 12.2: relative Bruhat cells

Read at commit b5ca04e, where the supporting files are new.

**Status.** The paper row `schubert-relative-application` is open, correctly.

**Proves.** Comparison of thresholds and critical sets under a refinement with positive discrepancies (`schubert_refine_at`, `schubert_refine_matrix`, `schubert_common_critical`), and descent of coefficients along Galois orbits with b equal to the number of critical orbits (`schubert_descent`, [SchubertDescent.lean:98](../Manin/SchubertDescent.lean)). The discrepancy has the correct sign.

**Findings.**

**12.2-a. The constant is lost.** *Paper:* c(W, L) of Corollary 12.1, and Peyre's constant in the smooth anticanonical case. *Lean:* `schubert_cell_count` ([SchubertRelative.lean:19](../Manin/SchubertRelative.lean)).
- *Issue.* The hypothesis `hc` is the conclusion of Theorem 10.1 with an existential constant c > 0, and so is the conclusion. Neither the formula for c nor Peyre's constant can be recovered. The file says "Apply Theorem 10.1" but does not import or use `big_counting`.
- *Obligation.* Carry the explicit constant as a parameter, as `schubert_count` does, and add a separate statement for the smooth anticanonical case.

**12.2-b. The relative count is a rewriting.** *Lean:* `schubert_relative_count` ([SchubertRelative.lean:34](../Manin/SchubertRelative.lean)).
- *Issue.* It assumes the asymptotic with (ℓ, κ) and rewrites a and b. It should not be counted as progress on the asymptotic itself. Also, `SchubertRelative` does not import `SchubertRefine`: refinement and Galois descent are never composed, so the comparison with the Bott–Samelson coefficients in the paper's proof is not assembled.
- *Obligation.* State one theorem with the Bott–Samelson primes, a common refinement, the geometric primes of the F-resolution, both discrepancy matrices and the Galois action. Conclude that a is the maximum computed from (12.1) and that b is the number of Galois orbits of critical primes.

**12.2-c. The smooth anticanonical statement is missing.** *Paper:* the last sentence of Corollary 12.2. *Lean:* none; it is mentioned only in the description of `schubert-relative-application`.
- *Obligation.* For X_ς smooth and L = −K, apply case (S) to X_ς with the cell as open orbit, or prove a = 1, M = N, a single fiber, and ∑ c_y = α(X)τ(−K_X) with β(X) = 1.

**12.2-d. Resolution over F.** *Paper:* "an equivariant resolution preserving X°_ς", citing Bierstone–Milman. *Lean:* open row `schubert-relative-geometry`.
- *Issue.* The version we read (arXiv v1, Theorem 1.1) gives functoriality for smooth morphisms and an isomorphism off the singular locus in characteristic zero. It does not state equivariance. `docs/Big.md` supplies the missing step, functoriality applied to the action and projection maps, but the paper does not. The same document asks for control of the whole boundary, including strict transforms. Neither Theorem 10.1 nor the discrepancy comparison needs this.
- *Proposed change.* Add the one-line equivariance argument to the paper, and delete the boundary requirement from `docs/Big.md` or say where it is used.

## Introduction and §§1, 2, 4: Theorems 1–2, Proposition 1.1, Lemmas 1.2–1.3, Remark 1.4, Lemma 2.1, Lemmas 4.1–4.2, Proposition 4.3

**Readers.** Auditor A (Opus). Lead checked A-1, A-2, A-4, A-6, A-7, A-9 and A-10 against the Lean types, the register and the TeX, and recomputed the closures. A-3, A-5, A-8 and the source comparisons are single reader.

**Lead note on A-2.** This concerns case (S) and the abstract assembly only. It describes what the named theorems prove and is not a circularity in the project.

Read-only, no build run. Lean files are under `manin/Manin/`; TeX lines refer to `Manin-tori.tex`.
External sources read (arXiv versions, text extracted): Peyre 1806.11437, Hassett–Tschinkel math/9902073, Shalika–Tschinkel 1501.02399, Perrin 1211.1277, Tanimoto–Tschinkel 1104.0266, Chambert-Loir–Tschinkel math/0005015.

### Theorem 1 — anticanonical count
Status: headline conditional theorems only. (H),(G): `commonLimits_of_adelicComparison` (FromAdelic), `commonLimits_of_periodComparison` (FromGroup:38). (S): `toric_limits` (ToricLimits:21), `nil_counting_of_actions` (NilEnd), `relative_end` (RelativeEnd:37). None of these statements mentions a number field, variety, Picard group, metrized bundle or height.

Proves (on abstract data): (4.1) on interior directions + (4.6) + cone/pairing/measure data ⇒ (5), both closure equalities, αβτ > 0, and N(B) ~ αβτ·B(log B)^(b−1). Positivity of α is proved from generators (`alpha_pos_of_generators`), positivity of β from `card`. Removal of smoothing, change of metric and the group identity (4.3) are proved.
Assumes:
- internal results of the paper: (4.7) as `CompactBumpError`/`BumpError`/`PeriodComparison`, or directly (4.1)+(4.6) in (S); Prop 3.1 as `AdelicData.bounded`, `.volume`; Lemma 1.2 as `a ∈ interior C`; Lemma 1.3 as `hlow`; Thm 18.1 as `hgen`, `hp`; the uniform smoothed bound in (H) as `SmoothingFamily.bounded`.
- realizations: `CountingData`, `GroupHeight`, `MetricShift`, `LocalMetricRatios`, `AdelicData`, full support of ω, X(F) ⊆ Brauer set.

Findings:
- **[A-1] The register's closure of `theorem1`/`theorem2` omits the proofs of all three cases** (major; register)
  - Paper: 324–331, 405–445; Parts II, IV, V
  - Lean: register rows `theorem1`, `theorem2`, `translated`, `boxes`, `error`, `period-comparison`, `levels`
  - Issue: I computed the transitive closures (1103 and 1107 rows). They do not contain `nil-main`, `nil-conclusion`, `toric-application`, `rel-averaging`, `rel-solvable`, `v0` or `cusp-general`, all of which are open rows in the same file. `translated`, `boxes`, `error` have `requires = -`; `period-comparison` requires only `levels, group-height, adelic-data`. Hence the closure displays the main theorems of Parts II, IV and V only as undecomposed leaves. No register row has a source tag in §§13–17, so the (H) comparison has no decomposition at all. Conversely `theorem1` requires `period-common` unconditionally, although that route is for (G) only.
  - Obligation/correction: split into `theorem1-S`, `theorem1-H`, `theorem1-G`. S → `nil-main`, `toric-application`, `rel-solvable`; G → `period-common`, with `period-comparison` → a new row for Theorem 21.3, which requires `cusp-general` or the compact/rank-one alternatives; H → `adelic-comparison`, `adelic-moving`, with `error` and `smooth` restricted to (H) → new rows for §§13–17. State `theorem1`/`theorem2` as the conjunction.

- **[A-2] The common headline theorems assume the first bullet of Theorem 2** (major; restated conclusion; VERIFIED (types))
  - Paper: (4) 413–434, (4.1) 1620–1637, (4.7) in Prop 4.3
  - Lean: UniformLimits.lean:62 `commonLimits_of_compact` (`ht : CompactTranslated D dt C`, `hb`); FromGenerators.lean:38 `sectionFour_of_generators` (`ht : ∀ u ∈ interior …, TranslatedAt D dt u`); RelativeEnd.lean:37 (`h`); rows `common`, `generator-conclusion`, `translated`, `boxes`
  - Issue: the first conjunct `UniformFormula4` of `CommonLimits` and the premise `CompactTranslated` are the same statement after replacing ψ by ψ·e^κ (`formula4Along_of_translated`, FormulaFour.lean:41; the inverse substitution is equally valid). So for (S), `relative_end` has (4) and (4.6) as input. What is actually proved there is (4)+(4.6) ⇒ (5), closures, count. This is the paper's own reduction, so it is not circular, but these theorems are not evidence for (4). `toric_limits` has the analogous input as `TorusPartial` with the limit value already inserted.
  - Obligation/correction: describe `common` as "(4) and (4.6) imply (5), closures, count". The obligation for (S) is: for F-group G = T⋉N and X as in the paper, prove `BoxMass` for every radius and `TranslatedAlong D dt (deepFilter (Eff X)) id`.

- **[A-3] `PeriodComparison` carries the whole equidistribution statement for (G)** (major; restated conclusion; LIKELY)
  - Paper: (4.3), (4.7) (`eqn:groupaverage`, `eqn:target`)
  - Lean: GroupFamily.lean:60; FromGroup.lean:38; row `period-comparison`
  - Issue: by (4.3) the integral in `PeriodComparison` is ∫ S_t(k) f(k) dk. By `meanLimit_of_adelicData`, the predicate is equivalent to convergence of the smoothed sums to the expected value for all level bumps. Together with the proved smoothing removal this implies (4.1). Conversely, (4.1) for the translated metrics x ↦ H_k(x), uniformly for k in the bump support, implies it (hand argument, not checked in Lean). It is a faithful copy of hypothesis (2) of Prop 4.3, not a smaller technical input.
  - Obligation: for semisimple G, prove for every compact J ⊂ int Eff(X)^∨ and every level bump f supported in U₀ that ∫ Ψ_f(g)φ(g)ψ(u(g)−log(B)u)dν(g) − S^ad → 0 uniformly in u ∈ J. In the paper this is Theorem 21.3 together with (21.2).

- **[A-4] α, β and τ are not individually determined by the hypotheses** (major; missing identification / measure; VERIFIED (by hand))
  - Paper: 283–311 (covolume one, β = #H¹), `eqn:lattice`, `eqn:peyre`
  - Lean: Specialization.lean:22–40; AdelicData.lean:21–39 (`card`, `index : ℝ`, `dw`, `da`, `lattice`); FromGenerators.lean:20 `quotientSlice`; rows `transverse-measures`, `lattice`, `brauer-id`, `peyre-factors`
  - Issue: `dt`, `dw`, `da` are arbitrary additive Haar measures and `index` is an arbitrary positive real. All hypotheses of `commonLimits_of_periodComparison` are preserved by
    (dt, σ, index, ω, ν, dg) → (c·dt, c·σ, index/c, ω/c, ν/c, dg/c), c > 0. Indeed dt.map = index⁻¹·dw×da still holds; ν/c has limit measure ω/c; the mean (β/index)∫…dν is unchanged; a normalized bump becomes c·f, so ∫Ψ_f…dν is unchanged. This sends α → cα, τ → τ/c. Likewise, replacing the finite group B by B×B′ with trivial evaluations on B′, and dividing ω, ν, dg by |B′|, sends β → |B′|β, τ → τ/|B′|. Only αβτ is determined. The conclusion therefore cannot be read as "with Peyre's α, H¹-order β and Tamagawa τ".
  - Obligation/correction: in the application require `dw = volume`, `da = volume`, `index = i_U` as a natural number with i_U = #H¹(F,X*(G))·#(P_U^Γ)_tors; dt(fundamental parallelepiped of a ℤ-basis of Pic(X)^∨) = 1; B ≃+ H¹(F, Pic X̄) with injective evaluation B → (X(A) → ℂˣ) not required but the order identified; ω = ρ_{P_X}∏λ_v⁻¹ω_{H,v}. A wrapper structure (e.g. `NormalizedAdelicData`) would make this visible in the theorem type.

- **[A-5] Finiteness of N(B) is a data field without a register obligation** (minor; missing identification, register)
  - Paper: 1095–1098 (effective multiple of −K_X−εL and Northcott)
  - Lean: Specialization.lean:25–26 `window : ℝ → Finset P`, `mem_window`; row `geometry`
  - Issue: every theorem receives finiteness of {x ∈ U(F) : H(x) ≤ B} for all B from the structure. This is a consequence of Lemmas 1.2, 1.3 and Northcott's theorem over F, not part of the definition of the data. No row of `Dependencies.tsv` names it; the word Northcott occurs only in `docs/MixedSources.md`.
  - Obligation: add `northcott`, requiring `big`, `height-lower`: for L very ample and ε > 0 rational with m(−K_X−εL) effective and linearizable, H(x) ≥ c·H_L(x)^ε on U(F), hence finite windows.

- **[A-6] Dimension zero is not excluded in the manuscript** (note; manuscript)
  - Paper: 246–262
  - Issue: the trivial group is allowed in (S) and (G), and H = G in (H) (then L = [G,G] = G is spherical). In these cases X is a point, b = 0, κ = 0, Σ_X = ∅, while N(B) = 1 for large B, so (3) fails. Lean excludes this by `b_pos`. The README already raises the case H = G as a question to the authors; the trivial group in (S), (G) should be added to it.
  - Correction: assume dim U > 0. Then b ≥ 1 since X is projective of positive dimension.

Checked and found consistent:
- α: for dt = κ^(b−1) dκ dv one has ∫_{Eff^∨}e^{−κ}dt = (b−1)!·vol(Σ_X), so (2) equals Peyre's α with the factor 1/(b−1)! (Peyre 2021, before 3.29). `quotientSlice` is dt/dκ: dt.map e = ν⊗dz with z = κ. For P¹ it gives 1/2, also for one-point transverse space.
- Constants for P¹ over ℚ: N(B) ~ 12B/π², α = 1/2, τ = 4·6/π². For P¹×P¹: α = 1/4 and N(B) ~ (12/π²)²B log B = ατ². Exponent b−1 and `scale` agree.
- β appears once; D.omega is first restricted to the Brauer set and only afterwards identified with restriction to the closure. No circular use of the closure equality.
- ν = e^{−κ(u)}dg, left translation by Γ, x ↦ xk and Ψ_f(g) = Σf(γg) agree with (4.3).
Not checked: Peyre 1995 directly; proof terms; other auditors' rows (§§3, 5–12).

### Theorem 2 — translated boxes and joint distribution
Status: conditional. (4) on compact families: `UniformFormula4` (UniformLimits:18). Moving u_B: `MovingFormula4`, `movingFormula4_of_adelicComparison`. (5): `Formula5`.
Proves/Assumes: as in Theorem 1. A-1 to A-4 apply.

- **[A-7] The sharp-region forms of (4) and (5) have no Lean statement or row** (minor; register)
  - Paper: 449–455 (ψ = indicator of a compact polyhedron, answer to Peyre's Question 4.8), 1945–1946 (ψ = 1_Ω with vol(∂Ω∩Σ_X) = 0)
  - Lean: none. `Formula4Along` and `Formula5` require continuous ψ
  - Issue: Peyre's Question 4.8 is about h(x) ∈ D₁ + log(B)u for a compact polyhedron D₁. The continuous-test version alone is the variant in his Remark 4.9(ii). The claim in the paper is correct by sandwiching real nonnegative tests, but it is a separate deduction.
  - Obligation: if `UniformFormula4` holds and D₁ is compact with dt(∂D₁) = 0, then for continuous φ the normalized sum over h(x) ∈ D₁+log(B)u tends to β∫φdω·∫_{D₁}e^κdt, uniformly on compact J. Same for (5) with σ(∂Ω) = 0.

Checked and found consistent: `atTop ×ˢ ⊤` on the subtype J expresses uniformity in u; `deepFilter` is exactly divergence on every nonzero class of C, equivalent to divergence on nonzero generators; the sign e^{+κ} and the divisor B^{κ(u)}; removal of compact support in (5); the stronger range is given only for (S) and (H). Peyre's Question 4.8 has the same right side β·ν(D₁)·ω(X(A)^Br)·B^{κ(u)} with covolume-one dy.
Not checked: Hypothesis 3.27(i) of Peyre for every X in the paper.

### Proposition 1.1 — Picard sequence
Status: Lean coverage: none (searched source tags, `Picard`, `H¹`, `linearization`; only the models of Examples 9.3, 9.4 and abstract §7 index statements occur). InventoryCoverage.md says so too.

- **[A-8] Prop 1.1 is used by open rows but is not an obligation anywhere** (major; register, missing identification)
  - Paper: 787–817
  - Lean: none; consumers: `AdelicData.chart/boundary/index/lattice`, `LocalMetricRatios`, rows `dimension`, `lattice`, `ratios`, `brauer-id`
  - Issue: b = r + s − rk X*_F(G), the index i_U, the splitting into boundary and lift coordinates, and the G-linearizations used to define h_k(x) all come from this proposition. None of the consuming rows lists it.
  - Obligation: add rows
    1. `pic-exact`: 0→X*(G)→⊕ℤD_j̄→P_X→P_U→0 is exact and Γ_F-equivariant (Rosenlicht; smoothness of X̄);
    2. `pic-open`: P_U = 0, X*(H), X*(C_π) in (S), (H), (G), Γ_F-equivariantly (KKV 3.2(i), Sansuc 6.9) — riskiest step, because the identification must match the character by which the stabilizer acts on the fiber, used for the coordinates a_z in Part IV;
    3. `pic-index`: in (S) coker(ℤ^J→Pic X) = H¹(F,X*(G)); in (H),(G) it is P_U^Γ; hence dt = i_U⁻¹dt_D da;
    4. `pic-linear`: unique linearization on all of Pic X̄ in (H), on boundary bundles in (G), with Galois descent.
Checked and found consistent: L_χ with e·h = χ(h)e for the stated relation; i_U and dt = i_U⁻¹·coordinates (index of ℤ^b ⊂ Pic becomes covolume i_U of Pic^∨ in coordinates); the one-point mass 1/(i_G κ₁), tested on PGL₂ ⊂ P³ (i=2, κ₁=2, mass 1/4 = mass for −K = 4H).
Not checked at source: KKV, Sansuc (not accessible).

### Lemma 1.2 — bigness
Status: none. Row `big` (open) states only interior membership. `isCompact_dualSlice` uses it as hypothesis.

- **[A-9] The coefficient statements are not registered** (minor; register)
  - Paper: 979–987
  - Lean: none; row `big`
  - Issue: `big` omits −K_X = Σκ_jD_j, κ_j ≥ 1, and κ_j ≥ 2 for unipotent G. The first is needed to realize `GroupHeight.pairing` together with ν = e^{−κ(u)}dg, and for the count in Lemma 4.2 in (G); κ_j ≥ 1 enters Cor 21.4.
  - Obligation: for a basis of Lie(G), the section δ of −K_X has divisor Σκ_jD_j, κ_j ≥ 1; for unipotent G, κ_j ≥ 2; and −K_X ∈ int Eff(X), since it is a combination with strictly positive coefficients of generators that span Pic(X)_ℝ (in (H): boundary divisors and colors, Perrin 3.3.9).
Checked and found consistent: HT 2.7 (≥1 for G-varieties, ≥2 for G_aⁿ); ST Prop 7.3 (≥2, one-sided action suffices); TT Prop 1.2 (right action and left-invariant form, matching the paper's convention for σ); CLT Lemma 2.4; Perrin 3.3.9 (boundary coefficients 1, color coefficients positive integers), 2.1.3, 2.2.2, 4.1.1. The argument for κ_j ≥ 2 and the bigness argument were verified by hand.

### Lemma 1.3 — support
Status: partial. `translatedConeSupport_of_generator_bounds` (ConeControl:43) proves (1.6) from lower bounds on generators and a strictly positive functional.
Assumes: `hlow` (the first assertion of the lemma), `hgen`, `hp`. No Lean for the base-locus argument.
No defect found beyond A-5. Obligation for `height-lower`: for L effective with G-linearized Lᵐ, the base locus of |Lᵐ| is G-stable and disjoint from U; bounded norms of a basis of sections at each v, ≤ 1 at almost all v, and the product formula give ⟨L,h(x)⟩ ≥ −C on U(F).
Checked: the paper's choice of t₀ in −int Eff^∨ has the correct sign; the same statement is Peyre 2021, Lemma 4.5 (without the equivariance that gives exactly U).

### Remark 1.4
Status: none, and nothing to prove. Consistency: `AdelicData` keeps lift coordinates Z separate, and `meanLimit_of_untwisted` requires escape only in boundary coordinates, as in the text after (4.5). No defect found.

### Lemma 2.1 — Brauer sum
Status: partial. `sum_brauer_eval` (Brauer:25) proves orthogonality, `isClopen_brauerSet` clopenness, for any finite group with multiplicative continuous evaluations.
Assumes: `BrauerEvaluations`, `AdelicData.card : D.beta = card B`. Both Br_X ≅ H¹(F,P_X) and #H¹ = β are open (`brauer-id`); see A-4 for why `card` alone does not fix β.
Obligation: (i) Br(X̄) = 0 by rationality; (ii) Hochschild–Serre with the rational point; (iii) evaluation of classes normalized at the rational point is multiplicative, continuous on X(A), and trivial on X(F).
Checked: normalization at the base point gives a homomorphic section Br_X → Br(X), as multiplicativity of `ev` requires; the indicator sum holds on X(A), not only on U(A). No manuscript defect found.

### Lemma 4.1 — variation
Status: partial. `uniform_variation_of_ratios` (Motion:40), `bounded_variation_of_ratios`.
Assumes: `LocalMetricRatios` (Motion:18), i.e. the height change is a finite sum of logs of continuous positive ratios at (k, x·g) for k in each compact set. Lean proves only the compactness step. The premise is satisfiable: index by (place, basis class), with good places equal to one on G(o_v). Its realization in (H) needs `pic-linear` (A-8).
No defect found. Direction h(gk) − h(g) evaluated at x·g is correct for a right action.

### Lemma 4.2 — box bound and upper count
Status: conditional. General implication: `boxMass_of_smoothedBound` (Smoothing:23). (G): `boxMass_of_groupVolume`, `upper_of_groupBoundary` (GroupBoundary:41), where `SmoothedBound` is proved from the volume bound of Prop 3.1. In (H) `SmoothedBound` stays an input, as in the paper.

- **[A-10] The register makes the (G) upper count depend on Theorem 18.1** (minor; register)
  - Paper: Lemma 4.2, proof (uses only u_j bounded below and κ_j > 0)
  - Lean: GroupBoundary.lean:41; rows `boundary-upper`, `group-upper`, `window-only` → `control` → `support` → `generators`
  - Issue: `generators` is sourced to §1 and Thm 18.1, and `boundary-upper` also has `smooth` and `boxes` in its closure, though the theorem assumes neither. C is a free parameter in `upper_of_groupBoundary`. In (G) one may take C = Σℝ≥0 D_j: then a = Σκ_jD_j is interior by κ_j > 0 and s = 0, the classes D_j are in C and nonzero, and `TranslatedConeSupport` needs only lower bounds for u_j. So no information about Eff(X) is needed, as in the paper.
  - Correction: add a corollary with C the boundary cone (inputs: κ_j > 0, D_j a basis of Pic(X)_ℝ, u_j bounded below), and attach `boundary-upper` to it rather than to `generators`, `smooth`, `boxes`.
Checked: uniformity in all centers t; B ≥ 2; boundedness of Ψ_f from discreteness; e^{m+1} summation and the b = 1 case.

### Proposition 4.3 — criterion
Status: headline conditional. `commonLimits_of_adelicComparison`, `movingFormula4_of_adelicComparison`, and for (G) `commonLimits_of_periodComparison`. The implication of the proposition is largely covered on abstract data; the instantiation is open.
- Hypotheses (1), (2) appear as `SmoothingFamily.bounded` and `CompactBumpError`/`BumpError`, which is faithful (they are hypotheses in the paper too; see A-3 for their weight).
- Order of limits is right: the bump is chosen after the tolerance and before B → ∞. Comparison is required for each fixed bump only.
- Metric change: h′ = h + m, H′⁻¹ = e^{−κ(m)}H⁻¹, ω′ = e^{−κ(m)}ω; signs agree with the metric-change paragraph at 1819–1838.
- `SlabLimits`, `TailBound`, `IntervalTests`, `LocalizedMeasures` are not residual assumptions of the final theorems: they are derived from (4.1), `BoxMass` and compact control. Older theorems that still assume them (`count_asymptotic_of_truncation`, `sectionFour_of_localizedMeasures`, `count_asymptotic_of_intervalTests_and_boxes`) should not be cited as headline results.
- Manuscript proof of (4.8), the tail bound and the closure argument checked by hand; no gap found.
Not checked: (H)-specific formula `eqn:smoothed` and everything in Part IV.

## §§5–6: Lemma 5.1, Proposition 6.1, Lemmas 6.2–6.3, Corollary 6.4

**Readers.** Auditor C (Opus). Lead checked C-1, C-3, C-4, C-5, C-6 and C-8 against the Lean types, the register and the TeX. C-2, C-7 and the sample computations are single reader.

No sign, direction, indexing, exponent or constant error was found in these five results. The findings concern interfaces, register edges and two citations.

### Lemma 5.1 — contraction from a central character
Status: partial conditional. `first_layer_contraction` (k = 1), `cofinite_higher_contraction` (k > 1).

Proves, for abstract groups with a logarithm map: the bracket and Jacobi level shifts; a rational ξ with ℓ([log g, ξ]) nonzero and additive; the orthogonality argument; equality for k = 1; the coset-supremum bound for k > 1. `cofinite_localLayer` derives `LocalLayer` at almost all places.

Assumes:
- literature: BCH (`BCHExpansion`/`LayerBCH`), the local annihilator inclusion (`htate`), completion of the different (`hdiff`);
- realization: surjective local logarithms, log g⁻¹ = −log g, polynomial integral coordinates, a unitary representation with the stated phase and level invariance.

Findings:
- **[C-1] The two Lemma 5.1 theorems are not used by the unipotent application** (major; missing identification)
  - Paper: TeX 2011–2077; used at 2156–2182 and 2331–2348.
  - Lean: `CofiniteContraction.lean:31`, `FirstContraction.lean:19`, `NilResidue.lean:17` (`NilLayerAt`), `NilLocalChart.lean:22`, `NilOnPrimes.lean:36`. Rows unipotent-contraction, nil-local-model.
  - Issue: no other file refers to either theorem. Corollary 6.4's chain takes `NilLayerAt` as a premise at each place, inside `NilResidue`. That premise restates the ingredients of Lemma 5.1 (additive f, integral line h(t), conjugation, commutator = t·f(g), conductor test). It is not the norm bound, which Lean then proves. But no theorem derives `NilLayerAt` from `LocalLayer`. The only theorem that concludes it, `padic_higher_layer` (`PadicResidue.lean:14`), takes the same identities as hypotheses.
  - Obligation: from `LocalLayer θ n lv O U Z ξ v`, ℓ vanishing on level n+2, `T(h t) ∈ L v` for h t ∈ U v, and χ(z) = θ_v(ℓ_v(log z)) for z ∈ Z v, prove `NilLayerAt T R χ (L v) θ_v f O_v` with f(g) = ℓ_v([log g, ξ]), S = Z v and c = ℓ_v∘log. Treat n = 0 characters by the first alternative with f = ℓ_v∘log. Lean's χ is the conjugate of a character pulled back from the quotient, so choose ℓ with the matching sign.

- **[C-2] f is an additive function on points, not one F-morphism N → G_a** (minor; missing identification)
  - Paper: TeX 2013 ("nonzero F-homomorphism"), used at 2342 to obtain a pole.
  - Lean: `additive_map_of_layer` (`LayerFunctional.lean:35`) returns f : G → K. `NilResidue` quantifies F, θ, f, O existentially at each place. `pole_component_of_identity` (`PoleComponent.lean:38`) needs a section s on the open orbit. Rows unipotent-layer, nil-pole, nil-local-model.
  - Issue: nothing in the types ties the local f at different places, or the section with the pole, to the same rational ℓ and ξ. This link is what justifies one pole order m and uniform O-constants in `NilAtPrimes`.
  - Obligation: define the regular function s = ℓ∘ad(·)(ξ)∘log on N. Prove s ≠ 0, s(1) = 0 and that it is a homomorphism. Prove that its value at every local point is the f of C-1, and take m from its pole on one geometric component.

Checked and found consistent:
- Lean level n is paper level n+1. With k = n+2: ξ ∈ 𝔫_{k−1}, ℓ on 𝔫_k, killed on 𝔫_{k+1}.
- R_{zw} = R_zR_w for right translation; ghg⁻¹h⁻¹ has logarithm +t[log g, ξ], phase θ(t f(g)).
- Exponents: squared norm is bounded by |average|² for k = 1 and by the first power of the coset mass for k > 1, in both texts.
- Quantifiers: ξ first, then the cofinite set, then the vector and the measure.

Not checked: the cited pages of Tate, Milne, Lang and Sutherland.

### Proposition 6.1 — averaging on the compact quotient
Status: conditional. `averaging_of_centralActions` (`StageActions.lean:56`), via `averaging_of_phase_slices`.

Proves: the induction from a transitive stage to a trivial stage, central approximation, Cauchy–Schwarz with fixed S₁, product decay, and passage to all continuous tests. Assumes: scalar limits (paper (1)), `LevelAction`, `CentralAction`, measure preservation, and `PhaseSlices` for each generator.

Findings:
- **[C-3] `PhaseSlices` assumes the conclusions of Step 2; the paper's hypotheses (2)–(4) are not the hypotheses in Lean** (major; internal result assumed)
  - Paper: TeX 2109–2127 (hypotheses), 2155–2200 (Step 2).
  - Lean: `UnipotentAverage.lean:23` (`PhaseSlices`), `SliceSplit.lean:19`. Rows avg-operators, avg-integral, avg-slices, avg-all.
  - Issue: the premise contains operators A_v, their locally constant dependence on y_v, the contraction by ρ on Ω_v, preservation of admissibility, and the evaluation/averaging identity (in `SliceSplit`). These are what the paper derives from (2)–(4) and Lemma 5.1. It is not the final limit, so there is no circularity. The premise is derived from tube data for one parameter value by `nil_phase_of_tubes` (`NilSplitTubes.lean`). For several parameters the operator step is `exists_relative_operator` (`RelativeOperator.lean:21`), for a single open embedding of A₀ × G. No theorem has the paper's general statement.
  - Obligation: state a theorem with a countable 𝓘, maps y_v(ȷ, g), clopen Ω_v, compact open slices, W_i constant on slices, the finite partition of (3) and the bounds (4). Derive `PhaseSlices` from these and Lemma 5.1, then apply `averaging_of_centralActions`. Until then describe the Lean result as a reduction of Proposition 6.1 to its one-place operators.

- **[C-4] Rows for Lemma 5.1, Proposition 6.1 and Lemma 6.3 are not upstream of Corollary 6.4** (minor; register)
  - Lean: none. Rows unipotent-contraction, avg-all, shell-application, nil-conclusion, nil-main, nil-translates, nil-local-tests.
  - Issue: the dependency closure of each nil row just named omits unipotent-contraction, avg-operators, avg-integral, avg-slices, avg-induction, avg-all and shell-application. avg-all and shell-application are required by no row. The nil rows could all be closed with these paper results still open. (avg-span and tube-application are upstream.)
  - Correction: either add edges nil-local-model → unipotent-contraction, shell-application and, after C-3, nil-conclusion → avg-all; or record that the nil chain uses a separate specialized route and that closing it does not close those rows.

Checked and found consistent:
- Stage n acts by N_{n+1}(𝔸); stage 0 is transitive, the last is trivial. Fourier projection gives the conjugate phase, and Lean keeps the conjugate.
- The operator is the average over g⁻¹·(slice), acting on the right; left translation of the slice is correct.
- PhaseSlices is chosen before the product test and is uniform in i. S₁ is fixed during the limit in i.
- Factor 1 − (1 − ρ²)μ_v(Ω_v). Coset masses enter as ρ², handled by 4C ≤ q.
- Manuscript proof: no gap found in Steps 1–3.

Not checked: every proof term of the `Slice*`/`Cylinder*` files; I read statements and the main compositions.

### Lemma 6.2 — first-contact tubes
Status: partial conditional. `contactTube_*` (`ContactTube.lean`), `proper_atlas_mass` (`ProperAtlas.lean:63`), `split_model_estimate` (`SplitModelMass.lean:22`).

Proves: clopenness, height, mass formula and q⁻¹ + O(q^(−3/2)) from a local model. Assumes: adapted charts with the metric law (`ModelFiberChart`), total mass 1 + O(1/q), point counts on the component and on the deleted locus. These are geometric or literature inputs, not the mass conclusion.

Findings: no defect found beyond the open realization rows.

Checked and found consistent:
- Mass N(q−1)/q^(d+1) for the raw measure and N(q−1)/(q^(d+1)ω) for the relative one agree with the TeX.
- The raw measure omits the Artin factor, which cancels in the normalized measure.
- Example P¹/ℚ, N = G_a: tube |x|_p = p has raw mass (p−1)/p², total 1 + 1/p. This matches d = 1, N = 1.

Not checked: nonemptiness of `ModelFiberChart` for an actual compactification; the statement in Lang–Weil.

### Lemma 6.3 — functions with a boundary pole
Status: partial conditional. `shell_tube_bounds` (`ShellTube.lean:16`), `exists_padic_estimates` (`PadicStandard.lean:8`), `padic_stratum_estimates` (`PadicStratumEstimate.lean`).

Proves both estimates of (twoest) from cell data: coset mass at most (2C+2m)/p and character average at most 1/2. Assumes: disk charts, a numerator nonzero modulo p off an exceptional set, the two point counts, and a character of ℚ_p with kernel ℤ_p.

Findings: no defect found beyond C-2 and C-4. The numerator hypothesis is a chart identity, not one of the two estimates.

Checked and found consistent:
- For m = 1 the average is −1/(p−1). For m > 1 Lean shifts the top digit of w by p^(m−1) instead of using the paper's derivative argument; this is valid because the numerator is then unchanged modulo p^m and p > m.
- Small numerical check with p = 5, 7, 11, m = 1, 2, 3, f = x^(−m) and (1+x)x^(−m): averages −1/(p−1) or 0, and coset masses at most m/(p−1).
- p > m is required in Lean and is covered by "sufficiently large".

Not checked: uniform construction of charts and numerators by spreading out.

### Corollary 6.4 — unipotent mean and uniform limit
Status: conditional. `nil_mean_and_uniform` (`NilCorollary.lean:29`) states both limits. `nil_distribution_of_galois_primes` (`NilFromGalois.lean:37`) is a later counting theorem.

Proves: both limits from volume bounds, central actions and `PhaseSlices`; separately, counting and uniform translated counting from restricted-product presentations and split-place charts. Divergence of reciprocals of split primes is proved without Chebotarev (`galois_split_reciprocals`, `GaloisReciprocals.lean:18`).

Findings:
- **[C-5] No theorem states Corollary 6.4 from the reduced hypotheses** (minor; premises proved elsewhere, not wired in)
  - Paper: TeX 2315–2329.
  - Lean: `NilCorollary.lean:29` assumes `hb` (box bound), `hv` (volume limit) and `hph` (`PhaseSlices`). `nil_volume_of_presentations` (`NilAdelic.lean:66`) and `nil_phase_of_tubes` supply these, but they are combined only inside `NilFromPlaces.lean` and `NilFromTubes.lean`, whose conclusions are counting statements. Row nil-conclusion.
  - Issue: the later theorems also require cone generators, an interior anticanonical class, a slice measure and β = 1, none of which Corollary 6.4 needs. Their conclusions do not include the two limits of the corollary.
  - Obligation: add a theorem concluding both limits from `NilPresentation`, the action data and `NilSplitTubes` (or `NilAtPrimes` with a Galois field), omitting those Section 4 hypotheses. All the required steps are already in the repository.

- **[C-6] Covolume one is a joint condition on the same dg** (minor; measure)
  - Paper: TeX 1969–1975 (volume one), 2315–2329.
  - Lean: `NilFromGalois.lean:37`: `[IsProbabilityMeasure π]` with `hπ : π = (dg.restrict s).map x`, and `hν`, `hpres` identifying exp(−u)dg with the product of the given local measures. Rows unipotent-action, nil-quotient, nil-adelic-realization.
  - Issue: together these say that the product of the chosen local Haar measures gives N(F)\N(𝔸) volume one. `docs/SectionFive.md` mentions the computation, but the row nil-quotient says only "probability". Normalizing dg separately for the quotient would change the constant.
  - Obligation: for the product of self-dual measures in exponential coordinates, prove vol(N(F)\N(𝔸)) = 1 by induction on central fibers, and use this same dg in `NilPresentation`. Add this wording to nil-quotient.

Checked and found consistent:
- Left rational quotient, right action, sum over δk. All boundary coordinates tend to infinity through the product order.
- Limit = ∫φ dω_H · ∫ψ dw · ∫Φ. Here dw is Lebesgue in the boundary basis, which is the lattice measure since the D_j are a basis of Pic(X).
- Local factor ∏ζ_{F_j,v}(1)⁻¹ and global factor ∏ρ_{F_j} match the TeX normalization.
- The smoothed limit has factor ∫₀^∞ W(y)dy.
- P¹/ℚ by hand: 4·(6/π²)·(1/2) = 12/π², the known count constant for H = h².
- An open level contains the local level at almost all places; the exceptional set depends on the character and the generator, not on the translate.

Not checked: the ray-class and `PlaceData` inputs of `NilPresentation` (Section 3), and the Section 4 passage to counting.

### Manuscript notes
- **[C-7] Citation for closed subgroups of N** (minor; citation gap; VERIFIED for arXiv v1)
  - Paper: TeX 1968–1969, citing [ST, §2.11] for "Closed subgroups are connected and correspond to Lie subalgebras".
  - Lean: none. Row milne-unipotent.
  - Issue: §2.11 of arXiv:1501.02399v1 says exp and log are biregular between upper triangular nilpotent and unipotent matrices, takes G connected, and identifies log(G) with its Lie algebra. It does not state connectedness of all closed subgroups or the correspondence. The assertion is standard in characteristic zero. I did not see the published version.
  - Correction: cite a text stating the correspondence. `docs/SectionFive.md` proposes Milne, Corollary 14.7 and Theorem 14.37; I did not check those numbers.

- **[C-8] Lemma on height variation is used outside its stated setting** (note; manuscript)
  - Paper: `lemm:variation`, TeX 1662, follows "We first consider (H) and (G)". It is used for unipotent groups at 2352 and 2358.
  - Lean: `GroupHeight.ratios` is assumed for the group concerned, so Lean is unaffected.
  - Correction: add a sentence that its proof (norm ratios on X(F_v) × N(F_v), equal to one on X(F_v) × N(𝔬_v) at almost all v) applies for h_k(x) = u(xk).

Citation checked: Stacks Tag 031T is Lemma 10.157.6, for a Noetherian normal domain; part (2) is the height-one intersection, as used. Stacks Lemma 33.9.3 was not checked.

## Mechanical checks

**Reader.** Checker R (Sonnet, medium effort), on commit `6025062`, by text parsing and the repository's own scripts. This is a comparison of names, counts and hashes, not a mathematical judgment.

**Passed.** All 3424 Lean names in the register exist and are reachable from `Manin.lean`. The source hash of each of the 103 numbered results matches `Inventory.tsv`. `check.py --plan` and `inventory.py --tex` pass. The dependency graph has no cycle or unknown id. No `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` occurs in code.

**Findings.**

- **M-1. Stale counts in `docs/InventoryCoverage.md`.** Checked rows, stated → recounted by source tag: Corollary 3.4, 29 → 17; Lemma 4.1, 12 → 3; Lemma 4.2, 12 → 11; Proposition 4.3, 30 → 12; Lemma 8.1, 319 → 310; Theorem 10.1, 131 → 190 (and one checked data row); Proposition 11.2, 41 → 50; Corollary 12.1, 0 → 33. The differences for §§3–4 and Lemma 8.1 match rows tagged by equation or section rather than by the result. The open rows `big-fixed-application` and `schubert-split-application` are missing from the table. *Proposed change:* regenerate the table from the register and state the counting rule.
- **M-2. Checked rows outside every open paper closure.** 787 of 3390 checked rows are not upstream of any open paper row. The largest groups are Example 9.3 (217 of 221), §19 (128 of 128), §33 (69 of 69), Example 9.4 (59 of 90) and Corollary 6.4 (37 of 230). These rows may still be used in Lean. The register does not show what they are for.
- **M-3. Results without rows.** At `6025062`, 70 of the 103 results had no row tagged with their number. Rows for Corollaries 12.2 and 41.1 were added in `b5ca04e`. Lemma 4.1, Lemma 7.1 and Example 9.3 have checked rows but no open paper row, so a queue built from open paper rows will omit them.
- **M-4. Duplicate name.** `Manin.scale_pos` is declared in `Scale.lean` and again as a private theorem in `UnitaryScaleCost.lean`. This is harmless but confusing to text tools.
