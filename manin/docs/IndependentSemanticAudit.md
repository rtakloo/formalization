# Independent semantic audit

This report compares the numbered results of arXiv:2612.37749v1 with their Lean statements and with the register `Dependencies.tsv`. It separates what Lean proves from what it assumes. A successful build is not treated as evidence that a manuscript theorem is complete.

## Scope and method

- **Source.** The TeX, PDF and source archive match the hashes pinned in `docs/InventoryNotes.md`.
- **Lean.** Branch `manin/2612-37749-bootstrap`. Results 10.1, 12.1 and 12.2 were read at commit `b5ca04e`. Other sections may have been read at the preceding commit `6025062`; the new commit adds only Schubert files and their register rows.
- **No builds.** To keep memory free on this machine we ran no Lake build and no `#print axioms`. Statements about proofs rest on reading the source and on the token search in the mechanical checks below.
- **Other branches.** At the end of the audit the bootstrap branch was still at `b5ca04e`. Work on the arithmetic branch is not covered; see "Work on other branches" below.
- **Edits.** Only this file was changed. Changes to Lean or register files are proposals.

**Who checked what.** The lead auditor and all mathematical readers are separate sessions of Claude Opus 5.6. The mechanical comparison was done by Claude Sonnet 5.6. Each section names its readers. "Single reader" means that one agent made the finding and nobody else confirmed it. "Lead checked" means that the lead reread the cited statement afterwards, knowing the finding. Only the second reading of 10.1, 12.1 and 12.2 was made without sight of the lead's conclusions. All readers are the same model family, so their errors may be correlated.

## Main findings

1. **No manuscript theorem is complete in Lean.** Every headline theorem is conditional. Its hypotheses contain the geometric and arithmetic identification of the objects in the paper. The register marks the corresponding paper rows as open, except as noted in 5.
2. **No circular argument was found**, and no error in a constant, sign, exponent, direction or measure was found in the statements compared. Several checked theorems do take a main analytic conclusion as a hypothesis and transport it: `schubert_count`, `schubert_cell_count`, `schubert_relative_count` (12.1-a, 12.2-a, 12.2-b), and the first limit of Theorem 2 in `commonLimits_of_compact` and `relative_end` (A-2). They should not be cited as evidence for that conclusion.
3. **Constants are often determined only as products.** In Theorem 10.1 the local factors are not tied to the paper's integrals (10.1-c). In Theorems 1 and 2 the hypotheses fix αβτ but not α, β and τ separately (A-4). The order β is not linked to H¹(F, Pic X̄) in the toric chain (D-2). The constant is lost in Corollary 12.2 (12.2-a).
4. **Proved steps are not always joined.** Lemma 5.1 is not used by the chain for Corollary 6.4 (C-1). The two halves of Lemma 9.1 are not composed (E-1). Lemmas 8.2 and 8.3 are not connected to Proposition 8.4, nor that to Corollary 8.5 (D-3, D-4). The fiber comparison for Theorem 10.1 is computed and discarded (10.1-d).
5. **The register understates what is open.** The closures of `theorem1` and `theorem2` omit the open rows for case (S), everything in §§13–17 for case (H), and (V₀) for case (G) (A-1, F-1, G-1). Example 9.3 has no open row although its application is open (D-5). Two open rows stand for Proposition 11.2, and each omits inputs (E-8).
6. **Case (G) in general depends on (V₀)**, whose source is an external formal proof with no refereed version that we could find (G-3). The paper applies it only in Lemma 26.2. It is a strong input: it implies that rational points on a variety of general type are not Zariski dense (H-3). Cases (S) and (H) do not depend on it.
7. **Manuscript.** Theorem 1 fails for a zero-dimensional U, which the definitions of (S), (H) and (G) allow (A-6, F-5). The other points are citations that do not state the result in the generality used: Brion for Corollary 12.1 (12.1-e), equivariance of the resolution for Corollary 12.2 (12.2-d), closed unipotent subgroups in §5 (C-7), uniformity in Ghorpade–Lachaud (B-8), and Peyre's constant in Theorem 42.1 (J-5). We believe that each is repairable by a better reference or a short argument. One further step is stated without proof or reference and was left as a question: the use of the highest root in the strongly orthogonal system of Lemma 31.2 (I-7).

### Proposed register changes

| Change | Finding |
|---|---|
| Split `theorem1` and `theorem2` by case; connect (S) to `nil-main`, `toric-application`, `rel-solvable`; (G) to a row for Theorem 21.3 and its three alternative inputs; (H) to new rows for §§13–15 | A-1, F-1, G-1 |
| Require all of §§22–27, not only `v0`, in `cusp-general`; add Eff(X)^∨ = Λ_ad in two rows | G-2, G-6, H-1 |
| Add rows for Proposition 1.1 and for finiteness by Northcott; complete `big` | A-5, A-8, A-9 |
| List `big-counting` directly in `big-theorem`; merge the two rows for Proposition 11.2 with the union of their inputs | 10.1-g, E-8 |
| Connect the nil rows to `unipotent-contraction`, `avg-all`, `shell-application`, or record that they use another route | C-4 |
| Move the analytic inputs out of `ProductModel`, or add them to `global-product`; drop `twisted-volume` from `volume-bound` and `volume-zero` | B-1, B-3 |
| Add `brauer-id` to the toric rows; add application rows for Lemma 7.1 and Example 9.3; complete `unitary-example-application` | D-1, D-2, D-5, D-7 |
| Complete `rel-model`, `rel-tubes`, `rel-averaging` | E-4, E-6 |
| Make `schubert-cells-application` require `schubert-split-application` | J-1 |
| Record the residue hypothesis for the §19 rows and tag them by lemma | G-7, G-8 |
| Add paper rows for §§28–35 with Theorem 21.3 as their output, and connect the unused §32–§34 rows to them | H-2, I-1, I-2, I-12 |
| Regenerate `InventoryCoverage.md` | M-1, J-2 |

## Coverage

All 103 rows of `Inventory.tsv` are covered. None of the results in §§23–35 has a Lean statement.

| Results | Readers | State |
|---|---|---|
| Theorem 10.1, Corollaries 12.1–12.2 | lead and K, separately | complete |
| Theorems 1–2, Proposition 1.1, Lemmas 1.2–1.3, Remark 1.4, Lemma 2.1, §4 | A, lead checked | complete |
| §3, Lemma 8.1 | B, lead checked | complete |
| §§5–6 | C, lead checked | complete |
| Lemma 7.1, Lemmas 8.2–8.3, Proposition 8.4, Corollary 8.5, Examples 9.3–9.4 | D, lead checked | complete |
| Lemma 9.1, Proposition 9.2, Propositions 11.1–11.2 | E, lead checked | complete |
| §§13–17 | F, lead checked | complete |
| §§36–42 | J, lead checked | complete |
| Theorem (V₀), Lemma A.1, §§18–22 | G, lead checked | complete |
| §§23–28 | H, lead checked | complete |
| §§29–35 | I, lead checked | complete |

"Lead checked" refers to the findings named at the start of each section, not to every line of it.

## Work on other branches

The audited base is `b5ca04e`. The lead compared the register of the arithmetic branch and read the two audit documents of the source-audit branch. No Lean file on either branch was audited.

- **`manin/2612-37749-arithmetic` at `fa1ee38`.** It left the bootstrap branch at `ab268d2`, and adds 260 register rows, mainly for §§3, 7, 8, 19, 33 and 34. Its rows for §19 and its progress notes describe the marked measure, its moments, reinsertion and domination, which the section on Lemma 19.2 lists as missing. Its rows for §§7–8 bear on D-1 and D-2, and those for §3 on B-1, B-2, B-4 and B-9. These findings, and G-7, G-8 and I-2, should be checked again after a merge. On that branch the closures of `theorem1` and `theorem2` still contain neither `v0` nor `cusp-general`, and nothing requires `cusp-general`.
- **`manin/2612-37749-source-audit` at `d6b151c`.** It contains a separate inventory audit, which also finds 103 results, and a literature audit that was not used here. That audit discusses sources for §§13–15 and §41, including Anderson's formulas for the coefficients in Corollary 12.1. They are relevant to 12.1-e and F-1. We did not check its conclusions.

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

## §3 and Lemma 8.1: Proposition 3.1, Lemmas 3.2–3.3, Corollary 3.4, Lemma 8.1

**Readers.** Auditor B (Opus). Lead checked B-1 to B-3, B-5 (including the equivalence argument, by hand), B-6 and the definition behind B-9 against the Lean types and recomputed the closures. B-4, B-7, B-8, B-10, B-11 and the source comparisons are single reader. The composition proposed in B-11 has not been compiled.

LIT = cited literature, REAL = geometric or arithmetic realization.



### Proposition 3.1 — uniform box masses and translated adelic limits
Status: headline conditional theorem `adelicVolume_of_productModels` (AdelicVolume.lean:25). Zero-class forms: `volumeInputs_of_productModels`, `volume_of_peyre_models`. Rows volume-bound, volume-zero, volume-ramified, global-product open.

Proves: from a `ProductModel` for every f in `coordinateProducts p`, the bound (3.1) on all translated balls and the limit for all f in C(Z,ℂ), ψ in C_c(ℝ^I,ℂ), with value ∫f·e dω·∫ψ for α in B and 0 otherwise. Density and transport are proved, and no translated limit is assumed.

Assumes:
- REAL: `PlaceData` at good places; the measure identity νY = c•(restrictedMeasure × pi ν).map p; the height and phase formulas; `ProductFactors` (Artin/Peyre identities, c = ρ_{P_U}); the kernel description B = ker d; separation of points by p.
- LIT, inside the model: `FieldCountInput`, `TwistInput`. LIT, separate: `SimplePoleTauberian` for α not in B.

- **[B-1] Analytic number theory sits inside the "geometric" hypothesis `ProductModel`, and its register row does not record it** (major; missing identification / register)
  - Paper: TeX 1505-1518, 1574-1589.
  - Lean: ProductModel.lean:47-48; FieldCounts.lean:18 `FieldCountInput`; IdealTwist.lean:23 `TwistInput`. Row global-product.
  - Issue: `ProductModel` requires `∀ j, FieldCountInput (primeModulus (F j) S) (ρ j)`, a power-saving ideal count in degree ≥ 2, and `∀ j, TwistInput (t j)`. For a twisted tag the latter contains `IdealContinuations`: holomorphic continuation of the ideal series of χ and its conjugate, and of the deleted zeta series minus its pole, to a neighbourhood of Re s ≥ 1. The row global-product ("Construct the restricted-product presentation", type data) has 214 dependencies. They include none of grs, grs-zeta, ray-descent, ray-input, tate-zeta, unitary-general-tate, unitary-voight, ordinary-zeta or hecke-analytic. So the listed requirements do not suffice to close it. The docstring ("No translated limit is part of the model") is true but does not say this.
  - Correction: move the two conjuncts out of `ProductModel` into named theorem hypotheses, or add fields-bound's count inputs and the chosen character route to `requires` of global-product.

- **[B-2] The ramified case uses Tate continuation and a Tauberian theorem for finite-order characters, although a finite-order route is already proved** (major; hypothesis too strong / not wired)
  - Paper: TeX 1337-1342 (χ_j has finite order), 1515-1517 (finite order follows from GRS).
  - Lean: AdelicVolume.lean:25 (`hta : α ∉ B → SimplePoleTauberian`); ProductModel.lean:60, 85. Unused alternative: FiniteVolume.lean:34 `finite_volume_of_fields_zero`, FiniteCount.lean:47 `finite_volume_of_narrow_zero`, FiniteTwist.lean:33 `FiniteTwistInput`. Rows volume-ramified, volume-models, fchar-vanish, fchar-specialize.
  - Issue: every χ_j in Proposition 3.1 has finite order. The finite-order theorems give the same zero limit, including omitted coordinates, from GRS and Milne V.4.6 with no L-function continuation and no Tauberian input. Their only register consumer is twisted-volume, and no Lean declaration on the Proposition 3.1 path uses them. `FiniteTwistInput` yields `ValidRow`, not `TwistInput`, so it cannot be fed to the present `ProductModel`. The Tauberian premise is demanded even when the only reason for vanishing is an omitted coordinate (SectionThree.md says this; the unused alternative is not mentioned there).
  - Obligation: replace `∀ j, TwistInput (t j)` by `∀ j, FiniteTwistInput S (t j)` (or by `∀ j, TwistBounds (t j) ∧ ValidRow (placeNorm V) (twistRow hcov (t j)) (twistMean (ρ j) (t j))`), drop `hta`, and prove the α ∉ B branch with `finite_volume_of_fields_zero` followed by `tendsto_volume_transport`.

- **[B-3] Register path for the box bound is too large** (minor; register)
  - Lean: FieldLimit.lean:36 `volumeBoxBound_of_fields`. Rows volume-bound, volume-zero.
  - Issue: the bound uses only the untwisted estimate and the ordinary count. Yet volume-bound requires twisted-volume, and so tate-zeta, unitary-kato, unitary-general-tate and hecke-analytic (path volume-bound → twisted-volume → hecke-analytic-row → hecke-means → ideal-analytic-input → tate-zeta). volume-zero has the same extra dependence. The real prerequisite is fields-bound, whose only literature is grs, grs-zeta.
  - Correction: drop twisted-volume from volume-bound and volume-zero; keep fields-bound, fields-limit. This matters for planning: §4 needs only these two rows.

- **[B-4] The residue classes, their characters and the tags are not connected** (major; missing identification)
  - Paper: TeX 1334-1343, 1581-1584.
  - Lean: ProductModel.lean:48 (`t j = .trivial ↔ d α j = 0`). Rows purity-criterion, local-fibers, ray-input.
  - Issue: A, G_j and d are arbitrary abelian groups and an arbitrary homomorphism. Nothing in Lean says that A is Br_U, that d is the residue map, that `.omitted` means a geometrically nontrivial residue, or that a `.twisted` weight is the character of ∂_jα. The theorem is still sound, because the twisted local estimate ties the weight to the phase. But purity is then a hypothesis of the form B = ker d.
  - Obligations: (i) ker(Br_U → ⊕_j H¹(F_j(D_j),ℚ/ℤ)) = Br_X, modulo constants; (ii) H¹(F_j,ℚ/ℤ) → H¹(F_j(D_j),ℚ/ℤ) is injective with image the geometrically trivial classes; (iii) the idèle class character attached to ∂_jα takes at a uniformizer of a good degree-one prime the value of exp(2πi inv_v α) at a first contact. Item (iii) fixes the sign and is the riskiest.

Checked and found consistent:
- The scalar: c = ρ_{P_U} enters once, pX = c∏ρ_j, and l_X = l_U∏ζ gives the normalizations `eqn:peyre` and `eqn:nu`. Archimedean boundary factors are 1 (`boundaryZeta_arch`), as in TeX 1458-1460.
- `atTop` on ℝ^I is the limit "all t_j → +∞", and the empty index set is allowed. Sign convention ψ(u − t) is the paper's.
- Each product test may use its own S, with νY, uY, χ and ω fixed first.
- The hypotheses are satisfiable in form for 𝔾_a ⊂ ℙ¹ (local data computed by hand).
- Manuscript proof: no error found.

Not checked: the numbered text of Colliot-Thélène–Skorobogatov (see B-7).

### Lemma 3.2 — good-place mass and first contacts
Status: partial conditional, `pairedEstimates_of_goodReduction` (PairedReduction.lean:35). Row first-contacts open.

Proves: reference mass 1+O(q⁻²), and both contact expansions with variation error O(q⁻³ᐟ²). Assumes (all REAL, resting on Lang, Lang–Weil/GL and CTS): `OrderFormulas`, `ExceptionalCover`, `ReductionFibers`, and the cell identities.

- **[B-5] `OrderFormulas` is equivalent to the conclusion (3.2)** (major; restated conclusion)
  - Paper: TeX 1347-1350, 1364-1381.
  - Lean: LocalModels.lean:12 `DeterminantOrders`, :29 `OrderFormulas`. Row local-orders.
  - Issue: the normalized orders G, H and the matrices A, B are existential real data, with no link to #𝒢(k_v), #ℋ(k_v), X*(G) or X*(H). Suppose L_v = det(1 − C_v/q_v) ≠ 0, C_v has finite range and mass_v = 1+O(q⁻²). Take B to be 0×0, H = 1, A = −C and G = mass/L. Then tr C = tr B − tr A, mass = (G/H)·L, and G − det(1 − A/q) = O(q⁻²), since det(1+C/q)det(1−C/q) = 1+O(q⁻²). So `DeterminantOrders` holds. (A numerical instance behaves as claimed: the scaled error tends to 9.) Hence, once L has its Artin form, the premise says no more than the first conclusion. The Lean content is the determinant algebra, not Step 1.
  - Obligation: for v ∉ S prove ν_v(𝒰(𝒪_v)) = λ_v(P_U)⁻¹ · (#𝒢(k_v)/q^{dim G})/(#ℋ(k_v)/q^{dim H}) by Lang's theorem; prove #𝒢'(k_v)/q^{dim} = det(1 − q⁻¹Fr | X*(G')) + O(q⁻²) for connected linear G' with a uniform constant; prove tr(Fr|P_U) = tr(Fr|X*(H)) − tr(Fr|X*(G)). State the hypothesis with these objects, not with existential G, H.

- **[B-6] `ExceptionalCover` likewise carries little beyond its conclusion** (minor; restated conclusion)
  - Paper: TeX 1383-1395. Lean: LocalModels.lean:63, :73. Row local-cover.
  - Issue: no geometry is recorded. For atomless local measures and n ≥ 1, a residual set of mass O(q⁻²) has such a cover: take the first family empty, and cut the set into at most B·q^{n−1} pieces of mass at most A/q^{n+1}. So the premise is then equivalent to mass(R_v) = O(q⁻²). By contrast, `ReductionFibers` has real structure (equal normal parts, exact fiber mass L/qⁿ, point counts for each Frobenius value).
  - Obligation: index the two families by the points of 𝒵(k_v), codim 𝒵 ≥ 2, and of the smooth boundary, using GL Proposition 12.1 for #𝒵(k_v) ≤ deg·π_{n−2}.

- **[B-7] The purity citation cannot be followed from the repository** (minor; citation gap; VERIFIED (link), QUESTION (numbering))
  - Paper: TeX 1408, 1582 cite Chapter 3 of the 2021 Springer edition.
  - Lean: rows cts-kernel, cts-local, cts-pullback; docs/LocalSources.md:7-11, docs/DetectionSources.md.
  - Issue: the rows cite Theorems 3.7.2, 3.7.4 and Corollary 3.6.3 of a 31 October 2019 draft. The linked address redirects to www.ma.imperial.ac.uk/~anskor/brauer.pdf, which returned 404 on 31 December 2026. The notes say page numbers were not compared with the printed edition. I could not read either version.
  - Correction: give the numbers of the 2021 edition, with the hypotheses (ℓ invertible, regular scheme) re-read there.

- **[B-8] Uniformity in Ghorpade–Lachaud needs more than degrees** (note; manuscript)
  - Paper: TeX 1424-1437 bounds only degrees of the component closures and deleted loci, then cites Theorem 11.1 "with a common constant".
  - Issue: in the source the constant is (d−1)(d−2)q^{n−1/2} + C₊(X̄)q^{n−1}, and C₊ is bounded through the type (m,N,d), that is, the number and degrees of equations. The repair is short. C₊ depends only on X̄, twisting does not change X̄ up to a linear change of coordinates, and the spread-out family has bounded type.
  - Correction: add that sentence; in Lean require a uniform C₊, as LocalSources.md already notes.

Checked and found consistent:
- The trace cancellation tr C = tr B − tr A and the phases in Step 4: k = m·#H lifts, m = #(C/C₀), N_h = q^{n−1}/#C₀ (`ResidueCount`).
- Only degree-one primes carry first contacts; higher-degree cells are empty. The atom is at log(q)e_j.
- PGL₂ ⊂ ℙ³: reference mass is exactly 1 − q⁻²; boundary (q+1)² points, first-contact mass minus 1/q is O(q⁻²). ℙ¹ with 𝔾_a: minus q⁻² exactly.
- The same fibers give the twisted and untwisted estimates. The torus alternative `TorusOrders` belongs to Lemma 8.3, not to this lemma.

Not checked: spreading-out and the equality of geometric monodromy before and after reduction, beyond reading the text.

### Lemma 3.3 — twisted volumes in boxes
Status: headline conditional theorems, one per case. Rows ideal-regular, twisted-volume open.

Proves, on the constructed restricted product and for every ε > 0:
- box bound: `volumeBoxBound_of_fields`;
- main term: `twisted_volume_of_fields` (FieldLimit.lean:46);
- vanishing: `twisted_volume_of_fields_zero`, `finite_volume_of_narrow_zero`, `literature_volume_zero`;
- identity (3.5) on bounded Borel sets: `borelExpansion_of_fields`.

Assumes: the two `LocalEstimate`s (these are hypotheses in the paper as well), and GRS, or Voight + Poonen + Kato, with Milne V.4.6 for finite order.

- **[B-9] The literature-only vanishing theorem does not cover I' ≠ I** (minor; coverage)
  - Paper: TeX 1483-1490 ("if I' ≠ I or some χ_j ≠ 1").
  - Lean: LiteratureVolume.lean `literature_volume_zero`; CommonRows.lean:15 `characterTwist`. Row literature-volume-zero.
  - Issue: `characterTwist` returns only `.trivial` or `.twisted`, never `.omitted`, and the theorem assumes `∃ j, η j ≠ 1`. So omitted coordinates are covered only by the `TwistInput` theorem or the finite-order theorem. A mixture of omitted coordinates and infinite-order characters is not available from the three named literature inputs. The later applications I checked (TeX 2334, 2651, 3427) do not use that mixture, so this affects the claim "Lemma 3.3", not the main line.
  - Obligation: one theorem with index data (I' as a decidable subset, η_j for j in I'), `.omitted` off I', and hypothesis `(∃ j ∉ I') ∨ ∃ j ∈ I', η j ≠ 1`.

Checked and found consistent:
- GRS Theorem 1, read in arXiv:2208.06602v2: main term α_K φ(q)/|H_q| · x/Nq, x ≥ 1, error exponent 1 − 1/n plus a constant; §2 assumes K ≠ ℚ; classes include all real places; φ(q) = Nq∏(1 − 1/N𝔭). `GRSEstimate`, `grsTotient`, `NarrowLocal` and the degree ≥ 2 guard match. Degree one is proved separately.
- ρ_{j,S} = ρ_{F_j}∏_{v∈S}ζ_{F_j,v}(1)⁻¹ agrees with α φ(q)/Nq when the support of q is the primes over S. Conductor exponents may be larger without changing it.
- Milne V.4.6(a),(b), read in the source: `MilneModulus` and `RayAligned` match, with R_{>0} at real places, no condition at complex places and a uniformizer mapping to its prime.
- The final constant: masses of θ_v times ρ_{j,S} give the displayed product.
- The forward reference to Lemma 8.1 is not circular; its proof uses only literature.

Not checked: the Lean proofs themselves.

### Corollary 3.4 — one local restriction
Status: partial conditional: `uniform_place_boxes` (good places), `exceptional_place_bound` (fixed v), `uniform_nonintegral_mass`, `uniform_deletion_tail_of_inv_sq`. Row place-errors open.

Proves: (3.6) with one constant for all good v, t and Ω, and a v-dependent constant otherwise; O(q⁻¹) for nonintegral points; uniform summable tails at rate q⁻². Assumes: (3.1), and for each v a measurable equivalence X ≃ Y_v × Z_v carrying ν to μ_v × η_v with additive height.

- **[B-10] The place splitting does not follow from `ProductModel`, and is classified as geometry** (minor; missing identification / register)
  - Paper: TeX 1605-1613.
  - Lean: PlaceFamily.lean `uniform_place_bound`; RestrictedMeasure.lean. Row place-split (requires only geometry).
  - Issue: `ProductModel` gives νY as a pushforward under a merely measurable p, so no equivalence X ≃ᵐ Y_v × Z_v can be extracted from it. For the constructed `restrictedMeasure` the splitting is pure measure theory. I found no Lean statement of it.
  - Obligation: for each n give a measurable equivalence restrictedSpace R ≃ᵐ X n × restrictedSpace (R without n) carrying `restrictedMeasure` to μ n × (restricted measure of the remaining places), with ∑' u additive. Put ρ_{P_U} on the second factor. Then require the map p in the application to be a measurable equivalence.

Checked and found consistent: the center shift t − u_v(y_v); u_v = 0 on the inserted set; a uniform lower bound for reference masses; the measure ν_v, not ω_v; the codimension-two rate q⁻². Manuscript proof: no error found.

### Lemma 8.1 — cancellation for Hecke characters
Status: headline conditional theorem `unitary_lemma_8_1` (UnitaryGlobal.lean:113), and a cofinal version from literature alone, `literature_windows`. Row hecke-analytic open.

Proves: for a continuous unitary χ ≠ 1 on idèles, trivial on K^× and on the positive diagonal and unramified outside q, the sum over ideals prime to q of norm ≤ X is o(X), for χ and its conjugate. LIT inputs: `UnitaryGeneralTate` (Poonen 5.16), `UnitaryVoight`, `UnitaryKato`.

- **[B-11] All pieces of Lemma 8.1 for arbitrary S are present but not assembled** (minor; not wired / register; LIKELY (composition not compiled))
  - Paper: TeX 2517-2525 (any finite S containing the ramified places).
  - Lean: UnitaryGlobal.lean:113; `literature_windows` gives only `∃ T ⊇ S, ∀ U ⊇ T`. Rows hecke-analytic, ideal-analytic-input, unitary-tate-input open; unitary-lemma-apply has no consumer.
  - Issue: `unitary_lemma_8_1` still takes `UnitaryLocalData`, `UnitaryMellin`, `UnitaryContinuation`, `UnitaryFactorization`. Each is proved elsewhere or follows from the literature inputs. The open row instead runs through the generic tate-zeta row.
  - Correction: add, for arbitrary q and `h : UnitaryCharacter q χ`, with hv : UnitaryVoight K, ht : UnitaryGeneralTate K, hk : UnitaryKato,
    `unitary_lemma_8_1 h (unitary_voight_apply hv) ⟨valuation_integer_compact, unitary_matches_exists⟩ unitary_mellin_all (unitary_schwartz_continuation (unitary_specialize_tate valuation_integer_compact ht)) (unitary_factorization_of_full_zeta valuation_integer_compact (unitary_voight_apply hv)) (unitary_kato_apply hk)`.
    Then point hecke-analytic at it. It would be conditional on the three inputs only.

Checked and found consistent:
- Poonen, Tate's thesis, Theorem 5.16(a),(b), read in the source: convergence for exponent > 1; holomorphic except at |·|⁰ and |·|¹. `UnitaryGeneralTate` asks no more, for elementary tensors and some Haar measure. Tate's Main Theorem 4.4.1 (1950 scan) says the same.
- Kato Theorem 3.1 with d = m = ℓ = 1, read in arXiv:1406.0427: matches `UnitaryKato`. The paper cites Lang instead; Lean's substitution is legitimate.
- The norm has exponent 1 at real and 2 at complex places; a uniformizer has norm 1/q; exp t on the diagonal has norm exp([K:ℚ]t). So neither exceptional quasi-character meets the line.
- Characters trivial on finite idèles: such a χ is trivial on K^×, which is dense in K_∞^× by weak approximation, so χ = 1. The hypothesis χ ≠ 1 therefore excludes constant ideal weights.
- The complex Gaussian integral 2∫|z|^m e^{−2π|z|²}|z|^{2(s−1)} = πΓ_ℂ(s+m/2) was recomputed.
- Manuscript proof: 1 + Re(cχ) ≥ 0 for c = 0, 1, i, and the common residue are correct. No error found.

Not checked: Voight §26.2, Theorem 26.2.3 (the PDF exceeded the fetch limit or was not reachable). `UnitaryVoight` claims continuation of (s−1)ζ_K(s) to Re s > 0 with positive value at 1. That is a true classical fact, but I did not confirm the cited number. Lang Ch. XV §3 was not read.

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

## §§7–9, tori and worked examples: Lemma 7.1, Lemmas 8.2–8.3, Proposition 8.4, Corollary 8.5, Examples 9.3–9.4

**Readers.** Auditor D (Opus). Lead checked D-2, D-3, D-4, D-5, D-7 and D-8 against the Lean types, the uses of each theorem and the register closures. D-1, D-6 and the recomputations are single reader.


### Lemma 7.1 — measure of the norm-one torus quotient
Status: partial conditional (`Manin.torus_norm_mass`, `Manin.torus_kernel_compact`); no single theorem with the statement of the lemma.
Proves: given measures μ, ν on the quotient, both multiples of one μ₀ (factors |d_F|^{-d/2} and |d_F|^{-d/2}ρ⁻¹), a section disintegration of μ, the norm-coordinate disintegration of ν against ∏dtᵢ/tᵢ, and τ = i_T/s_T, then dc is finite, positive and has mass ρ·i_T/s_T. Compactness passes from T(A)¹/T(F) to ker ℓ on [T].
Assumes: Ono's formula `hOno` and source compactness `hk` (literature); the adelic quotient, log map, both disintegrations and the cohomological meaning of iT, sT (realization; rows tor-quotient, tor-measures).

- **[D-1] No composite statement or application row for Lemma 7.1** (minor; register)
  - Paper: TeX 2478–2486
  - Lean: TorusMass.lean:53 `torus_norm_mass`, TorusCompact.lean:12 `torus_kernel_compact`; rows tor-quotient, tor-measures (kind data), tor-mass, tor-compact
  - Issue: compactness and mass are in separate theorems on unrelated abstract types. The two open rows are data rows; closing them would leave no row that asserts the lemma. InventoryCoverage.md:28 says "No dedicated application row".
  - Obligation: add a paper row "for T/F, with [T]=T(F)\T(A) and ℓ_T as in TeX 2435, ker ℓ_T is compact and dc(ker ℓ_T)=ρ_M·#H¹(F,M)/#Ш¹(F,T)", requiring tor-mass, tor-compact, tor-measures, tor-ono, tor-loyy.

Checked and found consistent:
- Normalisation. LOYY Def. 2.2 divides ∏ω_v·∏L_v(1)ω_v by |d|^{dim/2}·ρ_T; this is exactly `hm`/`ht`, so dc = ρ·(canonical). No factor is counted twice. `torusNormMeasure` is dt/t on (0,∞) and −log carries it to Lebesgue measure.
- Independent source: Loughran (4.9) gives vol(T(A)¹/T(F)) = L*(X*(T),1)·|Pic T|/|Ш(T)|, with Pic T ≅ H¹(F,X*(T)) by his Lemma 4.1. It agrees with the lemma, and could be cited as a second source.
- Numerical test of the constant for norm-one tori of Q(√D), D = −4, −3, −7, −8, −11: real volume × local densities / #T(Z) equals 2·L(1,χ_D) to 15 digits (e.g. π/2 for D=−4). Predicted i_T/s_T = 2/1. This assumes one class for each torus (checked by hand for D=−4; for the others the agreement of the two sides is the evidence).
- Section: λ(exp(−t/[F:Q])) at all infinite places gives ℓ_T = t⟨m,λ⟩, with the local degree 2 at complex places included. Sign consistent with ℓ_T = −log|a^m|.
- (torjac): (pr,V_D)_* du = i_T dt dℓ. Pic(X)^∨ ⊂ Λ_D^∨ has index i_T and dt gives Pic(X)^∨ covolume one, so the factor is i_T, not 1/i_T. Lean `hj` has the same direction.
- Citation: in the published LOYY, Def. 2.4, Theorem 2.5 (Ono), eq. (2-1)–(2-3) and the compactness sentence are as the manuscript cites. In the arXiv version the same items are Def. 2.3 and Theorem 2.4 (one Remark fewer).

Not checked: Ono's 1963 original.

### Lemma 8.2 — characters and Brauer classes
Status: partial conditional (`Manin.torus_evaluation_criterion`, `Manin.torus_brauer_criterion`); application row tor-application open.
Proves: from an abstract diagram B→C→D with evaluation maps, a quasi-section q(v a)=aⁿ, a log map with section, #B = #ker r, injective evaluation on D, and lifting of torsion characters: a surjection B→𝓔 with kernel of order s_T, and s_T·Σ_χ e_χ = β·1_{BM}.
Assumes: Loughran 4.1, 4.5, 4.6, (4.5) (literature); dense image, local constancy, factorization through a, the exact boundary sequence and #B=#ker r (realization: tor-quasi, tor-comparison, tor-orders, tor-orbit-data).

- **[D-2] β is only #Br_X in Lean; the identification with #H¹(F,Pic X̄) is not in the dependency chain** (minor; register / missing identification)
  - Paper: TeX 2545–2561 (`β(X)` in eqn:torbrauer), definition of β in the Introduction, Lemma 2.1
  - Lean: TorusCriterion.lean:37 and TorusAssemble.lean:29 take `hβ : Fintype.card B = β`; rows tor-application, tex-partial, toric-application
  - Issue: β is a free natural number equal by hypothesis to the order of B. The row that states the needed equality, `brauer-id`, is not in the closure of tor-application, tex-partial or toric-application. tor-orders mentions cohomological kernel orders, but not Br_X ≅ H¹(F,P_X).
  - Correction: add `brauer-id` to the requirements of tor-orders or tor-application.

Checked and found consistent:
- Loughran Lemma 4.1, (4.5), Theorem 4.5, Corollary 4.6 read: number field, T any torus (4.6: T rational). Theorem 4.5 is 0→B(T)→Br_e T→(T(A)/T(F))^~→0 with ^~ = Hom(·,Q/Z), which matches `hlift` and `hsT`. (4.5) is Ш(T) ≅ B(T)^~.
- `torusSelected` = characters χ of ker ℓ whose extension by 1 on the section is trivial on q(R); `torusBoundary_mem_ker_iff` equates this with all χ_j=1. This is 𝓔.
- Direction: q:R→T from M⊂Z^J; n from the reverse lattice map. The multiplicity is s_T on the character side (not 1/s_T), as s_T·#𝓔 = β requires.
- The proof's order count (kernel has order β since H¹ of the permutation lattice vanishes) is correct.
- No hypothesis restates the conclusion.

Not checked: purity citations (Poonen, CTS).

### Lemma 8.3 — character integrals on boxes
Status: partial conditional (`torus_ordinary_limit`, `torus_unselected_limit`, `torus_box_limit`, `torus_box_bound`); rows tex-local, tex-row, tex-box open.
Proves: the limit ρ_M∫f dω∫ψ when a `ProductModel` with trivial boundary tags exists for every product test; limit 0 when one tag is nontrivial; both combined as a sum over selected characters; the uniform bound from a volume box bound.
Assumes: for every product test, a restricted-product model with local estimates and phases (internal result of the paper, TeX 2628–2663, not proved); Tauberian/Tate/zeta inputs (literature); the Artin factor identities.

No new defect found.

Checked and found consistent:
- Coefficient: ρ_{P_X} = ∏ρ_{F_j}/ρ_M and λ_v(P_X)=∏ζ_{F_j,v}(1)/λ_v(M) give (∏ρ_{F_j})∏λ_v(M)dω_{H,v}/∏ζ = ρ_M dω_H. `torus_product_factors` uses the same quotients, and `torus_peyre_scale` puts ρ_M on the Peyre measure once.
- Order formula λ_v(M)⁻¹ = #T(k_v)/q^d tested on the biquadratic torus with Frobenius of order 2: (q−1)(q+1)² on both sides.
- Phase: first contact has val(a)=v_{D'}, same as q_j of a uniformizer at the degree-one prime 𝔮. No inverse is missing.
- `hz` is quantified over all characters of H outside 𝓔, including those of infinite order; S may depend on χ. Order of quantifiers agrees with the proof.

Riskiest open step: tex-local (the O(q^{-3/2}) total variation expansion with phase χ_j(𝔮), for the actual X).

### Proposition 8.4 — partial sum over the torus
Status: headline conditional theorem `Manin.torus_partial_of_boxes` (TorusAssemble.lean:29); rows tex-duality, tex-quotient, tps-haar, tps-metric, tex-partial open.
Proves: absolute summability, a bound uniform in t, and the limit β∫_{BM}φ dω∫ψ dt, from Lemma 8.3 in the two forms `h0`, `hz`, the box bound `hb`, the mass `hm` (Lemma 7.1), the Jacobian `hj` (§7), the evaluation diagram (Lemma 8.2), the quotient map data, Haar scaling and local metric ratios.
Assumes: all of those. `h0` and `hz` are Lemma 8.3, not the conclusion; the passage to the partial sum (Fourier approximation, bump, unfolding, removal of the average) is proved.

- **[D-3] The output of the Lemma 8.2 and 8.3 theorems is not wired into the headline theorem** (minor; missing identification)
  - Paper: TeX 2683–2743
  - Lean: TorusAssemble.lean:29 (`hp`, `hcard`, `heval`, `hσ`, `h0`, `hz`) against TorusCriterion.lean:26 and TorusLimits.lean:23, 47; row tps-assemble
  - Issue: `torus_partial_of_boxes` takes the surjection p:B→E, its kernel order and the evaluation identity as hypotheses, although `torus_evaluation_criterion` constructs them. It is used nowhere in the repository. Likewise nothing derives `hz` for E=`torusSelected` from `torus_unselected_limit`, which needs d(χ)=(χ_j)_j and `torusBoundary_mem_ker_iff`. The steps look routine, but an index or character mismatch would be invisible now.
  - Obligation: state and prove the composite with H=ker ℓ, E=`torusSelected q ℓ σ hσ`, replacing hp, hcard, heval, hσ, h0, hz by the hypotheses of the two criteria.

Checked and found consistent:
- i_T·ρ_M = s_T·∫dc; `hm` and `hj` produce it.
- Orientation: `torusPoint c k (a,n) = (ak, c_k n)` with c_k n = k⁻¹nk, and γkn = γ(knk⁻¹)k. `hmap` is j(k)(c_k)_*dn = dn with j(k)=|det Ad(k)|⁻¹, equivalent to dn' = |det Ad(k)|dn in the paper. Γ acts on the left.
- `hν`: density exp(−κ(u)) = H⁻¹ against d^×a·dn.
- `hl`: D⁻¹(t,0)=t ∈ ker V_D, so "all t_j→+∞" is atTop on R^J.
- `LocalMetricRatios` is satisfiable for continuous adelic metrics and uses a finite set of places depending on the compact set only.
- End-to-end hand check on G_m ⊂ P¹ over Q, H=max², i_T=s_T=β=ρ=1: ν has density (1/ζ(2))·4 du₀du_∞ = ω_H(P¹(A)) du, and Σ_{H(γ)=e^{2t}} H⁻¹ has density 24/π² dt from #{H≤B} ~ (12/π²)B. Both equal 24/π². Hypotheses are satisfiable in this case.

### Corollary 8.5 — toric varieties
Status: conditional reductions `Manin.relative_torus`, `Manin.toric_limits`; rows toric-data, toric-application open.
Proves: from the partial sum with N=1 (Dirac mass), the translated limit and box bound; from these and cone data, the common conclusions of Theorems 1 and 2.
Assumes: the partial sum; multiheight, height, slice measure and Brauer identifications; generators of the effective cone; reciprocity.

- **[D-4] `relative_torus` and `toric_limits` are parallel, and no theorem goes from `torus_partial_of_boxes` to the common limits** (minor; missing identification)
  - Paper: TeX 2745–2759
  - Lean: ToricApplication.lean:20, ToricLimits.lean:21; rows toric-application-bounds, toric-limits
  - Issue: `torus_partial_of_boxes` ends with a general filter l and `torusOriginal`; `toric_limits` starts from `deepFilter C` and the `CountingData` weight. The needed links `toric_identity` and `torus_direction_eq_deepFilter` exist but are not composed. The comparison also needs `hcoord`: D⁻¹(t,0)_j = t([D_j]).
  - Obligation: a composite theorem with N=Unit, l=deepFilter(Eff X), a_j=[D_j].

Checked and found consistent: pr(u(γ))=h(γ) and H=exp(Σκ_ju_j) at rational γ; no normal crossings assumption needed; generators of Eff(X) are the D_j; β enters once.

### Example 9.3 — biquadratic norm torus
Status: conditional theorems `Manin.biquad_conclusion`, `Manin.biquad_alpha_of_sequence`; no open row.
Proves unconditionally: the local sign images (full at 3 for √2,√3; never full for √13,√17 at any finite or real place); H¹ and H² of the explicit lattice model (orders 4 and 2), vanishing of H² on proper subgroups; kernel orders 1 and 2 in the cochain model; the projective Jacobian −w⁻⁵ and toric logarithmic Jacobian; simplex volume.
Assumes: an abstract `BiquadSequence` S→P (never constructed for a compactification), the identifications w, hr, he of Brauer classes with cochains, hβ, duality `pair`, density and evaluation data, and for α the cone, lattice and anticanonical coordinates.

- **[D-5] Example 9.3 has no open row, so the register reads as if it were finished** (major; register)
  - Paper: TeX 3071–3132
  - Lean: BiquadConclusion.lean:38, BiquadSequence.lean:11; all 220 `biquad-*` rows have status checked, and the closure of `biquad-conclusion` contains no open row. InventoryCoverage.md:36 records "No dedicated application row".
  - Issue: every arithmetic and geometric identification is a theorem hypothesis, not a register obligation. Example 9.4 and Corollary 8.5 have an application row; 9.3 does not. A queue built from open rows will skip it.
  - Correction: add an open paper row `biquad-application`: for Y a smooth projective toric compactification of R¹_{F'/F}G_m and X=Y×P⁴, construct `BiquadSequence`; prove P_X torsion-free and split by F'; identify Br_e(T) with the continuous cochain classes compatibly with localization; supply duality and the evaluation diagram; prove that the right action extends, that the boundary has strict normal crossings, and the canonical class below. It should require tor-application.
- **[D-6] The weight 5 in −K_X is inserted by the height chart and not connected to the pole computation** (minor; missing identification)
  - Paper: TeX 3088–3093
  - Lean: BiquadAlpha.lean:26, BiquadSliceChart.lean (`biquadSliceChart`, `biquad_slice_anticanonical`), BiquadInfinity.lean, BiquadToric.lean
  - Issue: `biquad_alpha_of_sequence` computes the slice for ΣA_j+5Δ because the chart is so defined; o(0) is an arbitrary orbit, with no hypothesis that it is the hyperplane. `biquad_infinity_valuation` and `biquad_toric_parameter` have no dependents. That −K_X=ΣD_j+5H_∞ appears in no theorem or open row.
  - Obligation: div(σ_T∧dn₁∧…∧dn₄) = −ΣD_j−5H_∞ on Y×P⁴, as a clause of the row in D-5.

Checked and found consistent (recomputed independently):
- Smith normal forms of the cochain complexes: H¹(V₄,M)=(Z/2)², H²(V₄,M)=Z/2; for each order-two subgroup H¹=Z/2, H²=0. So i_T=4 and H¹(F,P_X)=Z/2.
- Decomposition groups: (2,3) has order 4 at p=2 and 3; (13,17) has order ≤2 at every prime tested up to 29, and by the argument elsewhere (17≡1 mod 8, 17≡2² mod 13, 13≡8² mod 17, product of two nonsquare units is a square). Table: (s_T,#𝓔)=(1,2), (2,1), product 2. Paper and Lean agree.
- α = (1/4)(1/5)/(b−1)! = 1/(20(b−1)!). Lean has 1/(20 n!) with b=n+1. Simplex volumes confirmed by simulation for n=1,2,3.
- Pole order five at infinity on P⁴; simple poles at toric divisors; the right action (ab, b⁻¹n+n₀) is correct and extends.
- M_F=0, so the boundary classes are independent; no ray is Γ-fixed.

No defect found in the manuscript.

### Example 9.4 — Borel subgroup of quasi-split SU(3)
Status: coordinate-model theorems only; row unitary-example-application open.
Proves: matrix and bracket identities, exponential coordinates, adjoint weights, classification of polynomial homomorphisms as tr(cx), the lattice model and its H¹ (order 1), the slice volume 1/20, pole order one and level bounds in a model chart.
Assumes: that the bundle, boundary, Picard lattice, canonical class and normal fiber of the actual X are these models.

- **[D-7] The open row omits the constants and the canonical class** (minor; register)
  - Paper: TeX 3192–3206
  - Lean: UnitaryExampleSlice.lean:89 `unitary_example_alpha`, UnitaryExampleCocycle.lean `unitary_example_beta`, UnitaryExampleLattice.lean:155 `unitary_example_class`; row unitary-example-application
  - Issue: the row requires only unitary-example-initial and unitary-example-fraction. The closure (33 rows) contains none of the alpha, beta, class, exactness or projective-action rows, and none of these has any dependent. The row description does not mention −K_X, the effective cone or α.
  - Correction: add unitary-example-alpha, -beta, -class, -exact, -projective-open to its requirements, and add to the description "−K_X=5A+4Δ, Eff(X)=R₊A+R₊Δ, α=1/20, β=1".
- **[D-8] `unitary_example_class` is arithmetic on pairs of integers** (minor; missing identification)
  - Paper: TeX 3192–3200
  - Lean: UnitaryExampleLattice.lean:155: rank of ℤ×ℤ is 2 and (2,0)+(3,0)+(0,4)=(5,4)
  - Issue: the doc comment and register description attribute the three terms to the base, the determinant and the projective bundle formula. None of these occurs in the statement. The chart in the α theorem has 5x+4y built in.
  - Obligation: for E=O⊕(L⊗n) of rank 4 on Y, −K_{P(E)} = −π*K_Y + 3A + 4Δ with Δ the divisor r=0. Alternatively compute the poles of da∧dξ: (1+3, 1) along D₀, D_∞ and 4 along Δ.

Checked and found consistent (recomputed):
- −K_X by both routes above: 4D₀+D_∞+4Δ ~ 5A+4Δ. α=(1/5)(1/4)=1/20. Lean: slice [1/5,1/4] in the unimodular chart (x+y,5x+4y), same value.
- β=1 (permutation lattice), b=2, i_T=1.
- Torus matrix has determinant 1; weights z²/z̄, z̄²/z, zz̄; bracket entry y x̄−x ȳ is skew; BCH term ½[ξ',ξ₀] with the correct order for right multiplication by b·exp ξ₀.
- Level bound q²/(q³−1) ≤ 2/q.

No defect found in the manuscript.

### Not checked (all results)
- Lemma 8.1 and Lemma 3.3 inputs behind `literature_volume_zero`; definitions in `CommonLimits` beyond their use here.
- Tactic proofs; only statements and definitions were read.
- Existence of smooth projective Galois-equivariant toric compactifications (used in Example 9.3) at the source.

## §§9 and 11: Lemma 9.1, Proposition 9.2, the conclusion of case (S), Propositions 11.1–11.2

**Readers.** Auditor E (Opus). Lead checked E-1, E-4, E-5, E-6, E-8 and E-9 against the Lean types, the uses of each theorem and the register closures. E-8 extends the lead's 10.1-g, and E-7 is the analogue for Proposition 11.1 of 10.1-c. E-2, E-3 and the numerical tests are single reader.


Overall: no result here is proved in Lean for an actual compactification. All seven assigned paper rows are open. I found no error in the constants, signs, map directions or log exponents, and no error in the manuscript proofs. The findings concern missing composition and incorrect register dependencies.

### Lemma 9.1 — A pole at fixed torus coordinate

Status: partial conditional. There is no Lean declaration stating the lemma. Row `rel-leading-form` is open with an empty Lean field.

Proves (abstract algebra):
- `relative_survive_local`: in a local ring with unique factorization, one branch keeps a pole of the chosen summand for every scalar correction.
- `relative_character_pole`: on one fixed component, given the leading-form data of each weight, it selects corrections c_i, an order d > 0 and a tangent functional D. The corrected sum has order exactly d (`(ι x)^(d-1) * g ∉ range ι`), Q ≠ 0, and D of the leading form at b equals Q(b).
- `relativeFiberEquiv`: the bijection U ≃ {π = 1} × T, on points only.
- `relative_field_kernel`, `relative_open_detect`: in characteristic zero a nonconstant regular function is detected by a point derivation.

Assumes:
- Geometric realization: the normal bundle, its function field, the action, weights, homogeneity, faithfulness of evaluation, a smooth affine open of the identity fiber, the SNC form of a^{-λ} at the centre of the curve, and properness.
- Internal and open: descent to a finite extension (`rel-descent`).
- None of the hypotheses restates the conclusion.

Findings:

- **[E-1] The two halves of Lemma 9.1 are never composed, and the target statement is not declared** (major; missing identification)
  - Paper: TeX 2785–2793; proof Step 1 against Steps 2–3.
  - Lean: `RelativeLocalize.lean:75`, `relative_survive_local`; `RelativeCharacter.lean:14`, `relative_character_pole`. Rows `rel-local-survive`, `rel-character`, `rel-descent`, `rel-leading-form`. Neither theorem is used by any other Lean file.
  - Issue: both theorems have a function called `m`, but they are different objects.
    - In `relative_survive_local`, `m i a` is indexed by the boundary **branches** i through one point, for one fixed weight. Its ring `R` is the local ring at the centre of the curve (dimension dim X at a closed point).
    - In `relative_character_pole`, `m i c` is indexed by the **weights** i at one fixed component. Its ring `R` is the local ring at the generic point of that component. The premise `hp : ∃ j, ∀ c, 0 < m j c` is the output of the first theorem.
    - The identification of these two pole functions and of the two rings is recorded only in prose (`docs/LeadSources.md`).
  - Obligation: define ord_{D'}(h) for h in F̄(X), and set m_λ(D',c) = max(0, −ord_{D'}(f_λ − c a^{−λ})). Prove:
    1. if the centre of the curve lies on branches D'_i with parameters x_i, then `relativeRegularAt e (x i) u` is equivalent to ord_{D'_i}(u) ≥ 0 (`relative_regular_iff_range` supplies the localization step and is unused);
    2. hence there are D' and λ_0 with m_{λ_0}(D',c) > 0 for all c;
    3. a single theorem whose conclusion is the displayed statement of Lemma 9.1, with `relative_character_pole` applied at that D'.

- **[E-2] Smoothness and integrality of the identity fiber are used later, but Lean has only a bijection of sets** (major; missing identification)
  - Paper: TeX 2843–2850 (V_1 × T ≅ V^×, so V_1 is smooth and geometrically integral of dimension dim N). Used at 2893–2931 (Lang–Weil) and 2992–2998 (codimension bounds).
  - Lean: `RelativeFiber.lean:16`, `relativeFiberEquiv`; rows `rel-geometry`, `rel-model`.
  - Issue: a bijection on K-points does not give smoothness, geometric integrality, the dimension, or the count p^{dim N}(1+O(p^{−1/2})) assumed in `RelativeFamily` and `RelativeCells`. The fiber need not be affine.
  - Obligation: construct π_T as a morphism V^× → T with π_T(u·b) = π_T(u)b. Prove that (z,b) ↦ z·b is an isomorphism of F̄-schemes and deduce the three properties from those of V^×. Then spread out this isomorphism together with z_0, ξ_0 and Q_f.

- **[E-3] Imprecise source pointers** (note; citation)
  - Lean/docs: `docs/LeadSources.md`.
  - Issue: Stacks 00NN is the whole section "Regular local rings". The fact used (quotients by part of a regular system of parameters are regular, hence domains) is Lemma 10.106.3, **Tag 00NQ**. Tag 0BXZ concerns rational maps from a normal curve to a proper variety, 0BI9 is the definition of an SNC divisor, and 0AG0 states that a regular local ring is a UFD. These three are applicable as used.
  - Correction: cite 00NQ in place of 00NN.

Checked and found consistent:
- Weight signs. (an)b = (ab)(b^{−1}nb) gives right weight −λ for f_λ, the same as a^{−λ}. This matches `hwt`, `hj` and `relativeFiberEquiv`.
- Scaling. `half` multiplies a term of pole order m by 2^m, and `hscale` has the signed order p − n in the correct direction.
- The logarithmic-form argument in Step 1, including the case where the corrected summand is regular.
- Test on B = G_m ⋉ G_a with λ of weight 1, in the surface with fiber coordinate z = an over a = 0: f = z/a, in(f) = z/w and π_T = w. There is no correction, and the differential along w = const is nonzero.
- Test where **P_f ≠ 0 is forced**: weight 2, coordinate z = a²n, blow up the fixed point (a,z) = (0,c) with c ≠ 0. On the exceptional curve a = x and z − c = xy, so f = c/a² + y/a. The order-2 leading form is the constant c times in(a^{−2}). After subtracting P_f = c a^{−2} the order is 1, with leading form y/w, nonconstant on the fiber. The anticanonical multiplicity is κ = 2. This agrees with the lemma and with `relative_correction`.

Not checked: Milne, Theorem 12.12(d) (the PDF was obtained but its text could not be extracted); Stacks 00FV and 01ZM.

### Proposition 9.2 — Conditions (2)–(4) at fixed torus coordinate

Status: partial conditional. Row `rel-tubes` is open. The nearest Lean theorems are `relative_split_divergence`, `relative_two_estimates`, `relative_square` and `relative_restricted_slice`.

Proves: from a partition into residue cells of equal mass with stated point-count bounds, the lower bound μ_v(Ω_v) ≥ 1/(8p), divergence over split primes, the coset bound ≤ C/p, and a contraction factor `relativeRate N` < 1 uniform in the slice. It also proves that fixed-slice Haar laws follow from a joint law on T × N (`relative_fixed_haar`).

Assumes:
- Geometric or arithmetic realization: cells, cell mass 1/p^{r+d+1}, total mass ≤ 2, |V_1(F_p)| ≥ (3/4)p^r, level and critical counts ≤ B p^{r−1} per chart, integrality of p^m(f − c), and the joint Haar law.
- None of these is a restatement of (2)–(4). The contraction and the divergence are derived.

Findings:

- **[E-4] The proof rows omit inputs: the integral measure at good places, and the product law already proved** (minor; register)
  - Paper: TeX 2913–2931, 2965–2981, `eqn:solmeas`.
  - Lean: rows `rel-model`, `rel-tubes`; `RelativeProject.lean:50`, `relative_fixed_product`.
  - Issue: the dependency closure of `rel-tubes` contains neither `first-contacts` nor `local-cover`. Cell mass p^{−dim X−1} and total mass 1+O(p^{−1/2}) require the metric measure to be the integral-model measure at good places. Also, `rel-product` (`relative_fixed_product`) gives exactly the law requested in the third block of `RelativeCells`, but no row requires it.
  - Correction: add `rel-product` and the row identifying ω_{H,v} with the model measure to `rel-model`. State there the identity p^{−κ_j} db dn_v = p^{−1} dw dy.

Checked and found consistent:
- Mass: |V_1(F_p)|(p^d + O(p^{d−1}))·p^{−dim X−1} = p^{−1} + O(p^{−3/2}), since dim X = dim N + d. Lean uses `1/q^(r+d+1)` with r = dim N.
- Lean proves only the lower bound 1/(8p), which suffices for (2). The stated asymptotic is not proved.
- Slice measure dn_v = p^{κ_j−1}dy'. In the example above dn = p dy with κ = 2.
- Order m > 1: p^{1−m}Z_p is not in the kernel of ϑ_v, so noncritical balls contribute 0. Order m = 1: the arc bound C(δ/π + 2/p) ≤ 1/2 with δ = π/(4C) is correct. Lean replaces it by a second-moment argument, with a valid uniform gap 1/(8N²).
- Quantifiers: the number of charts J, the bound B and hence N are fixed before p and before the slice. The constant c = P_f(a) may vary with the slice. This matches "uniformly in ȷ".
- K_iV_i = V_i and n_v^{−1}Ω̃ = n_{il}^{−1}V_i, with left stabilizers and right translations as in Proposition 6.1.
- The slices concern T(F_v) × N(F_v) with a fixed. The factor b varies only between slices.

Not checked: the proof of Proposition 6.1 and of the central-layer lemma (another auditor's range).

### Argument 9 — Conclusion of case (S)

Status: conditional reductions. `relative_criterion` gives the box bound and the translated limit, and `relative_end` / `relative_end_shift` give the counting conclusions. Rows `rel-averaging`, `rel-solvable` are open.

Proves: from Proposition 8.4 for all continuous tests (`ht`), phase families for every clopen rectangle and nontrivial central character (`hdata`), and mixed chart data, `relative_criterion` derives `BoxMass` and `TranslatedAlong`.

Assumes: Proposition 8.4 (internal), Proposition 9.2 through `RelativeFamily` (internal), the quotient [N] and its fundamental domain, central actions, heights, clopen Brauer set with ω = b·∏m_v (realization). The limit in `ht` has Φ = 1. The two-test limit is derived, not assumed.

Findings:

- **[E-5] There is no end-to-end theorem for the mixed case** (minor; missing identification)
  - Paper: TeX 3005–3070.
  - Lean: `RelativeCriterion.lean:43`, `relative_criterion`; `RelativeEnd.lean:16,37,44`, `relative_deep`, `relative_end`, `relative_end_shift`. None is used elsewhere.
  - Issue: `relative_criterion` concludes along an arbitrary filter `l`, `relative_deep` needs `comap (fun t => b.symm (t,0)) atTop`, and `relative_end` needs `deepFilter C`. The three are compatible, but no theorem fixes `l` and combines them.
  - Obligation: state one theorem with `l := comap (fun t => b.symm (t,0)) atTop`, whose conclusion is `CommonLimits ∧ MovingFormula4`. It should list all remaining geometric premises, and a separate statement should split case (S) into T = 1, N = 1 and mixed.

- **[E-6] Row `rel-averaging` omits premises of the theorem it applies** (minor; register)
  - Lean: `RelativeLimit.lean:36`, `relative_limit` (premises `hlev`, `hact`, `htrans`, `hR`, `hL`, `hcl`, `hmem`).
  - Issue: the closure of `rel-averaging` contains none of `avg-span`, `nil-quotient`, `brauer`. These rows supply the central layers and level subgroups, the quotient probability, and the clopen Brauer set. They enter only at `rel-solvable`, so `rel-averaging` could be marked done without them.
  - Correction: add `avg-span, nil-quotient, brauer` to `rel-averaging`.

Checked and found consistent:
- Product law e(a,n)e(b,m) = e(ab, (b^{−1}nb)m). Counting measure on T(F) times Haar measure on N(A) is left invariant. The lattice is T(F)N(F), and the quotient is N(F)\N(A).
- The unfolding x = γδ with γ ∈ T(F), δ ∈ N(F), and evaluation at k = 1.
- Rectangles: the constant β(X)ω_H(C)∫ψ sums to β(X)ω_H(X(A)^Br)∫ψ. Lean keeps the mass through `relative_rectangle_scale`.
- `relative_brauer` uses only that the class of γ in [T] is trivial.
- β appears once, in `hβ` and `ht`.

Not checked: Proposition 8.4, Lemma 8.3, and Section 4.

### Proposition 11.1 — Volumes on the group and the fibers

Status: conditional theorem `big_volume_law` (used through `big_arithmetic_volume`). Row `big-fibervolume-application` is open.

Proves: ball volumes are finite, c > 0, volume ~ c·B^a (log B)^{b−1}, and normalized height balls converge weakly on every finite set of places to the product of the normalized tilted local measures. The constant is `bigConstant` with I_v = `(μ v).real univ`.

Assumes:
- Literature: ζ-pole and ray-class estimates for [F_j : Q] ≥ 2.
- Realization: `BigPlacePresentation` (raw Haar product and height sum), `BigPlaceEstimate` (the analogue of `eqn:criticalmeasure`), `BigExceptionalLaw` at every place, and `BigIntegralBase`.
- Internal results of the paper: the estimate `eqn:criticalmeasure` (TeX 3371), finiteness of I_{y,v} at each bad place, and the bad-base bound `eqn:badbase` (TeX 3392). These are proved in the manuscript in Section 10 and are still open in Lean.
- No premise is equivalent to the asymptotic.

Findings:

- **[E-7] The Lean constant is an abstract one until the local measures are identified** (minor; measure, missing identification)
  - Paper: TeX 3408–3422 (`eqn:fiberconstant`), 3323–3345, and 3303–3308 for the measures.
  - Lean: `BigVolumeLaw.lean:26`, `big_volume_law` (arbitrary left-invariant `dx`, with `dy` the pushforward of their product); rows `big-raw-presentation`, `big-coefficient-identification`.
  - Issue: the theorem holds for any local normalizations whose product is `dy`. It therefore does not test that `dm` is the Tamagawa measure, including the discriminant factors at infinity or wherever they are placed. `big_arithmetic_rational` does force covolume one, through `π = (dg.restrict S).map x` with π a probability.
  - Obligation: with self-dual local measures, prove that the product measure transported by the coordinates of M has vol(M(F)\M(A)) = 1. Prove that the same `dg` occurs in 11.1 and 11.2, and that I_{y,v} is the integral with H_{L,v}(mσ_Y(y))^{−a}.

Checked and found consistent (constant):
- `bigConstant` = ∏_j(ρ_j/ℓ_j) / (a·(b−1)!) · ∏_v(I_v/∏_j ζ_{j,v}), identical to `eqn:fiberconstant`. The factor 1/a comes from ∫_{z≤0} e^{az}dz, the simplex mass is 1/((b−1)!∏λ_j) including b = 1, and the exponent is b − 1 (`bigScale`).
- `bigPlaceZeta` is 1 at infinite places, as in TeX 1458–1460. At finite places it is the product over **all** primes of F_j above v, including bad places. ρ_j is the full residue.
- `bigHeightProjection` is u^I with the noncritical part divided equally, and Σ_{j∈I}λ_ju_j^I = log H.
- The Lean premise κ_j > 0 for all j is satisfied, since the paper has κ_j ≥ 1 (TeX 983).
- Hand and numeric tests over Q with max-norm heights:

| Case | Predicted constant | Computed |
|---|---|---|
| P^1, O(1): a = 2, b = 1 | 2/ζ(2) = 1.215854 | 1.215855 |
| P^1×P^1, O(1,1): a = 2, b = 2 | 8/ζ(2)² = 2.956603 | 2.956612 (slope in log B) |
| P^1×P^1, O(2,1): a = 2, b = 1, sum over fibers | 4.185586 | 4.185587 |

- P^1, O(λ): c = 2/ζ(2) for every λ, as required by rescaling, since (1/λ)/a = 1/2.
- R_{E/Q}P^1 (one component, F_1 = E): `eqn:fiberconstant` agrees with Schanuel's constant for P^1 over E, including the residue, the archimedean integrals 4 and 4π, and |d_E|^{−1/2}. Schanuel's formula was quoted from memory, not from the source.

Not checked: Lemma 3.3 (`lemm:ideals`) and its Lean closure; the proof of `eqn:slice` (TeX 1849); the GRS estimate at its source.

### Proposition 11.2 — Rational points on a fiber

Status: conditional theorem `big_arithmetic_rational` (from `big_rational_of_blocks`), with split tubes from `big_split_of_sharp_places`. Two open paper rows: `big-fiberrational-application` and `big-fixed-application`.

Proves: #(kept γ with H(γ) ≤ B)/vol(H ≤ B) → 1, given `BigPlaceData`, `NilSplitTubes` for each nontrivial central character, the quotient data, metric ratios, and a closed null set containing the images of the deleted points at one place.

Assumes: realization data as above, and the first-contact charts `BigSharpPlaces` (internal and geometric). The volume asymptotic and the equidistribution in [M] are derived. No rational-point asymptotic is assumed.

Findings:

- **[E-8] Two open rows represent the same proposition, and each omits different essential inputs** (major; register)
  - Paper: TeX 3475–3540.
  - Lean: rows `big-fixed-application`, `big-fiberrational-application`, `big-split-chart-model`; `BigArithmeticRational.lean:40`, `big_arithmetic_rational` (`Dependencies.tsv:3412,3446,3447`).
  - Issue: dependency closures computed from `Dependencies.tsv`:

| Input row | in `big-fixed-application` | in `big-fiberrational-application` |
|---|---|---|
| `big-geometric-model` | no | yes |
| `big-local-model` | no | yes |
| `big-raw-presentation` | no | yes |
| `nil-quotient` | yes | no |
| `avg-span` | yes | no |

    - `big_arithmetic_rational` takes `f : BigPlaceData …`, which consists of the raw presentation, local estimates and local laws on the fiber. So `big-fixed-application` needs the three rows it omits.
    - It also takes `hact`, `hlev`, `hfib`, `hd`, `hπ`, which are the content of `avg-span` and `nil-quotient`. So `big-fiberrational-application` needs those, although its description asks for "quotient normalization".
    - `big-split-chart-model` does not reach `big-geometric-model` or `geometry`, although it is to construct "the actual critical character and its pole".
    - `big-projection-model` uses one row and `big-fiber-inputs` the other. Either row could be closed while its inputs remain open. `big-theorem` does reach all five inputs through its other requirements.
  - Correction: merge the two rows, with the union of their requirements, and point both consumers to it. Add `big-geometric-model` and `big-local-model` to `big-split-chart-model`.

- **[E-9] Source tag** (note; register)
  - Row `big-arithmetic-rational` is tagged "Theorem 10.1". Its Lean header and content are Proposition 11.2.
  - Correction: change the source to Proposition 11.2.

Checked and found consistent:
- Sides: Y = M\N, g = mσ(y), and the factor gσ(Mg)^{−1} ∈ M in `bigFactor`. The height is right N(o_v)-invariant, and translation by σ(y)^{−1}σ(y') leaves m fixed. No normality of M is used.
- Tube mass N(p−1)/p^{d+1} with d = dim N and N ~ p^{d−1}: this uses the **ambient** dimension on the fiber, as it should, since the slice over an integral y has the mass of the whole tube. It equals p^{−1}+O(p^{−3/2}).
- `big_tube_sharp` is the manuscript's transfer from f^♯ on the tube to f on the slice.
- The pole order m and the splitting field may depend on the character and are chosen before the place.
- Shell data: residues a·w^{−m}, at most m preimages, and the shift w ↦ w + p^{m−1} leaves f_0 unchanged modulo p^m.
- Deletion needs a null closed set at only one place, as in the text.
- No circularity: 11.1 enters 11.2 through `big_volume_law`, and neither uses Theorem 10.1. Rows tagged "Theorem 10.1" in the closure are local tools.

Open obligations, riskiest first:
1. Construct, at all large split p, the critical component D' on which f^♯ has a pole, with the integral extension of the quotient map to its open stratum and the residue-ball partition (`BigSharpChart`).
2. Prove the product formula and local estimate on each rational fiber, with y nonintegral at finitely many places (`BigPlaceData`).
3. For a proper Zariski closed Z ⊂ M, prove that the v-adic closure of Z(F_v) in the fiber closure is null for the image of H_v^{−a}dm, including its boundary points.
4. Identify the quotient, covolume one, and the action m ↦ mk as translation by σ(y)^{−1}kσ(y) on X.

Not checked: the Lean proofs of Proposition 6.1, used through `big_ball_mean`; Rosenlicht's theorem and [CLTvec, Theorem 7.4], which belong to Section 10.

## §§13–17: Proposition 13.1, Remark 13.2, Lemma 13.3, Lemmas 14.1–14.3, Theorem 14.4, Remark 14.5, Corollary 14.6, Proposition 15.1, Theorem 16.1, Proposition 17.1, Corollary 17.2

**Readers.** Auditor F (Opus). Lead checked F-1, F-2, F-3 (the type and the limit argument) and F-5 against the Lean files, the register and the TeX. F-4, the citation comparisons and the sphericity computations are single reader. F-5 overlaps A-6 and was found separately.


### Overall Lean coverage (applies to all 13 results)

**None of the 13 results has a Lean statement or a register row.** Searched: `Dependencies.tsv` source column for §13–§17 and for 13.x–17.x (0 hits); keywords unfold, spherical, Gorodnik, Borovoi, Kottwitz, Tamagawa, stabilizer, nondivergence, Ratner; `Manin/Period*`, `Orbit*`, `From*`, `Group*`, `Unfold*`, `*Unfold`. `hilbert/` and `nonvanishing/` are not imported (every `import` in `Manin.lean` and `Manin/*.lean` is Mathlib or Manin). `docs/InventoryCoverage.md:43-55` says the same.

Names that could mislead:
- `Period.lean`, `PeriodBound.lean`: left periodization over a discrete subgroup, and case (G) of Lemma 4.2. Not the periods (13.3).
- `OrbitCondition/Equality/Mass`: §6 group-to-compactification measures. Not rational orbits.
- `integral_period_window`, `torus_unfold`, `relative_unfold`: unfolding for a discrete group acting on the group itself. No stabilizer, no integration over Ω_z or R^s.
- `FromGroup.commonLimits_of_periodComparison`: case (G) only. Its `CountingData Γ A _` indexes points by a subgroup Γ.

What does exist is the landing interface for Prop. 15.1: `commonLimits_of_adelicComparison` (`FromAdelic.lean:31`) and `movingFormula4_of_adelicComparison` (`FromAdelic.lean:48`), both conditional on a `SmoothingFamily` (`BumpFamily.lean:18`), `AdelicData` (`AdelicData.lean:21`) and `BumpError`/`CompactBumpError`.


### Proposition 13.1 — unfolding into adelic periods
Status: no Lean. No manuscript defect found.
Proves: nothing. Assumes: nothing.

Obligations:
1. Disintegration of dg over z·G(A) for a smooth orbit map with connected stabilizer (local sections; Lang plus smooth lifting at almost all v).
2. **Riskiest:** density identity (13.5), dg = e^{h_z(g)} dν(y) d_r h, with d_r h *right* Haar, including the factor ρ_{P_U}∏λ_v(P_U)^{-1}.
3. Fibres of Log_z carry translates of Haar measure on G_z(A)^1 with mass τ(G_z), for da dual to X*_F(G_z); finiteness of [G_z]^1, also for nonreductive G_z.
4. a = a_z(σ) − Log_z(h) has absolute Jacobian 1.

Checked and found consistent:
- Sign of (13.2): e·(hg) = χ(h)(e·g), and the height is −Σlog.
- Density: dω_H = ‖e_z·g‖_H times the density transported to z, so the factor is ‖e_z·g‖_H^{-1} = e^{h_z}.
- Convergence factors: dividing ρ^{-1}∏λ_v(X*(G_z)) out of dg gives exactly (2.3) for ν. The discriminant powers match through the self-dual dx_v.
- SL_2 example: u ↦ a²u; du d^×a is right Haar and scales by |c|² on the left; e^{h_z} scales by |c|^{-2}.
- Averaging identity (13.8), including G(F) = ⊔ γ^{-1}G_z(F).

Not checked: [Kal, Thm B.0.3], [Kot88] at source.

### Remark 13.2 — étale covers
Status: no Lean. No defect found.
Obligation: restate 13.1 for W geometrically homogeneous, with a stabilizer only defined at points z ∈ W(F), and with the metric pulled back from −K_Y. A Lean version of 13.1 fixed to `H\G` with a rational base point will not apply to the twists W_ξ of §16. State 13.1 from the start for a transitive action over F̄ and a chosen z.

### Lemma 13.3 — Brauer sum over rational orbits
Status: no Lean. No manuscript defect found. Citations checked at source.

Findings:
- **[F-3] `BrauerEvaluations` cannot carry the sum over Br_U** (major (for planning); missing identification; VERIFIED (types))
  - Paper: TeX 4081–4089, (13.6), used at 4640–4650.
  - Lean: `BrauerVolumes.lean:16` (`ev : B → A → ℂ`, `continuous : ∀ c, Continuous (ev c)` on A = X(𝔸)); `AdelicData.lean:21` has one group B with `D.beta = card B`, i.e. B = Br_X. Rows `brauer-eval`, `adelic-data`.
  - Issue: (13.6) sums over the larger finite group Br_U. Evaluations of classes outside Br_X live on U(𝔸) and do not extend continuously to X(𝔸): if e_b did, testing Prop. 3.1 with φ = the conjugate of e_b would give the positive limit ω_H(X(𝔸))∫ψ instead of 0. By [CTX, Rem. 2.11] Br_U can contain transcendental classes, so Br_1 or H¹(F,Pic) is not a substitute.
  - Obligation: add a finite group B_U, evaluations `evU : B_U → Y → ℂ` that are measurable on Y = U(𝔸), an injection B → B_U compatible with ξ : Y → A, and prove Σ_{z} τ(G_z) 1_{Ω_z}(y) = Σ_{b∈B_U} evU b y.

Other obligations: (a) Br_U ≅ Pic(H) [CTX 2.10(ii)]; (b) support [CTX 3.2(ii), 3.3] with Ш¹(F,G)=0 (Kneser–Harder–Chernousov); (c) **riskiest:** mass formula τ(G_z)·#ker¹(F,G_z) = #Pic(H) for inner forms and for nonreductive connected groups; (d) ker¹(F,G_z) ↔ rational orbits in Ω_z.

Checked and found consistent:
- [CTX] (arXiv:0712.1957): 2.10(ii) gives Pic H ≅ Br X/Br k for G semisimple simply connected and H connected, the full Brauer group. 3.2(ii) gives equality of kernels. 3.3 assumes Ш¹(k,G)=0 and gives an adelic {g_v} ∈ G(𝔸). H need not be reductive.
- CTX uses G/H and left action. The paper's g∗h = h^{-1}g is the correct translation.
- The multiplicity m_Ω τ(G_z) = #Pic(H) is constant on an adelic orbit, including when τ(G_z) and ker¹ vary between orbits. For tori it reduces to Ono's #H¹(X*)/#Ш¹; for SO_n it gives 2.

Not checked: [Sansuc], [Kot], [Kal, B.0.4–B.0.5], [Cher] at source.

### Lemma 14.1 — fixed lines
Status: no Lean. No defect found.
Obligations: dim V^L ≤ 1 from an open Borel orbit (pure algebra, a good first target); saturation of a line in V⊗O_X is a line bundle with zero locus of codimension ≥ 2; effectivity and nontriviality; norm descent from F' to F.
Riskiest: the saturated equivariant sub-line-bundle on X_{F'}.
Checked: independence of f(v_i·g) because translates of f span V^∨; B_V ⊂ X∖U; if L_V were trivial the map to P(V) would be constant.

### Lemma 14.2 — comparison of m_V with heights
Status: no Lean. No defect found.
Obligations: (14.2) with the sign and 1/[F':F] normalization below; then uniform smallness of {|c_V|>R} in every box.
Riskiest: the order of choices. First choose a finite set of places from the summable O(q_v^{-2}) tail; only then choose compact subsets of U(F_v), since the constant in (3.6) for v∈S depends on v.
Checked: log‖v_z·g‖ = log‖ι_V(y)‖ + log‖ε_z·g‖_{L^{-1}}, so m_V = +⟨L_V,λ_z⟩ + c_V. ∏_{w|v}‖·‖_w is the local norm of a norm frame, so no extra local degree appears.

### Lemma 14.3 — nondivergence at fixed level
Status: no Lean. No manuscript defect found.

- **[F-4] State the literature input with one-place paths only** (minor; citation gap (for the register))
  - Paper: TeX 4276–4345. Source: [GO, §7.3 and Thm 7.2], arXiv:0803.1996v3.
  - Issue: GO's class P_d consists of polynomial maps K_v → G(K_v) for the single place v. GO's own deduction of Thm 7.1 then applies it to t ↦ g u(t) with g ∈ G_S, which is not in that class unless the other components are trivial. The manuscript's strong-approximation step (γ_0, C_∞, threshold δ/c_∞) supplies this, so the manuscript is fine.
  - Correction: a future `literature` row must quote 7.2 for paths trivial outside v_*, and prove the extension to constant components separately. Do not record Lemma 14.3 itself as [GO 7.2].

Checked: λ = γξ and Δ_i(λ^{-1}u) match w_P·(ξ^{-1}γ^{-1}p) with the same right action; GO allows every T>0; GO assumes G is K-isotropic and the paper treats the anisotropic case as compact; left multiplication by γ_0 keeps the degree; p = γ_0^{-1}p_0c gives C = C_0C_∞ and replaces γ by γ_0^{-1}γ.

### Theorem 14.4 — equidistribution of periods
Status: no Lean. No manuscript defect found.

Obligations, in order:
1. Step 1 (rational obstruction vectors project to F'-multiples of v_{z_i}).
2. Generic-conjugate lemma (countably many rational lines; algebraic condition on h).
3. Tightness from 14.3 (Northcott; polynomial bounded on arbitrarily large balls is constant; Fatou).
4. **Riskiest:** [GO, Thm 1.7(2)] as a literature input. It rests on measure classification for unipotent flows on S-arithmetic quotients, which nothing in `Manin/` provides.
5. M proper ⇒ not normal ⇒ contradiction with Step 1.
6. Passage from L̃_i-periods to [G_z]^1-periods.

Checked and found consistent:
- [GO 1.7] hypotheses at source: connected semisimple K-subgroups with a common strongly isotropic place, g_i ∈ G(K)π(G̃(𝔸)) (automatic here). Part (2) assumes only a weak limit in P(X). **The anisotropic-centralizer hypothesis is in (1) and in the last bullet of (2), not in the parts used.** M_0 ⊃ M(K)π(M̃(𝔸)), so M = G gives Haar.
- M and δ_i do not depend on the level; M_0 and g do. The paper says this correctly.
- The threshold and the outside-S bound in Step 2 do not depend on (i,h); only the radius does. This is the order the argument needs.
- |Nχ(h)|_𝔸 = 1 on G_z(𝔸)^1, so m_V(z,hg) = m_V(z,g).
- No circularity: 14.4 does not use 14.6, §15 or Theorem 1.

Not checked: the internal proof of [GO 1.7(2)] and of [GO 7.2].

### Remark 14.5
Status: no Lean. Correct: for a maximal torus in SL_2, L is trivial and not spherical. No obligation beyond that example.

### Corollary 14.6 — means on boxes
Status: no Lean. No defect found.
Obligation: fix ε, then v_*, then the cutoff for c_V, then pass to sequences (z_i,y_i,a_i,t_i). v_* must not change along the sequence.
Riskiest: y_{v_*} ∈ U(o_{v_*}) ⇒ y_{v_*} ∈ o·G(F_{v_*}) ⇒ G_z ≅ H over F_{v_*}, for *every* z with y ∈ Ω_z.
Checked: multiplicity ≤ #Br_U; the discarded mass is O(q_{v_*}^{-1}) uniformly in t; the error is O(ε‖Ψ‖_∞).

### Proposition 15.1 — comparison in (H)
Status: no Lean proof. Its two conclusions appear only as the unproved hypotheses `SmoothedBound` (row `smooth`, Lemma 4.2) and `BumpError` (row `error`, (4.7)). No manuscript defect found.

- **[F-1] The register graph has no path from Theorems 1–2 to the (H) argument** (major; register)
  - Paper: TeX 4600–4654. Lean: none. Rows `theorem1`, `theorem2`, `smooth`, `error`, `family`, `volume-ramified`.
  - Issue: rows `smooth` and `error` have empty `requires`. The transitive closures of `theorem1` (1103 rows) and `theorem2` (1107 rows) contain no row for §13, §14 or §15. They also omit `volume-ramified`, which no row requires, although Prop. 15.1 uses exactly this vanishing for Br_U∖Br_X (TeX 4643–4645).
  - Consequence: the graph shows `smooth` and `error` as open, but nothing in it says that in (H) they need unfolding, the orbit sum, equidistribution and ramified vanishing.
  - Correction: add open rows for 13.1, 13.3, 14.1–14.4, 14.6, 15.1 (and 16.1, 17.1, 17.2 as separate targets), literature rows for CTX 2.10/3.2/3.3, GO 1.7(2), GO 7.2, and the Tamagawa mass formula. Split `smooth` and `error` into (G) and (H). Make the (H) halves require `orbit-sum`, `unfold-orbit`, `mean-periods`, `volume-ramified`.

- **[F-2] No `SmoothingFamily` can be built for (H) from existing code** (major (for planning); missing identification)
  - Lean: `groupFamily` (`GroupFamily.lean:36`) is the only term of type `SmoothingFamily`. It takes P = Γ ≤ K, h k x = u(x·k), ξ : K → A.
  - Issue: for (H), P = U(F) is usually an infinite union of G(F)-orbits with infinite stabilizers, and h k x is the transported height 𝐡_k(x), not a function on one group coset. `GroupAverageIdentity`, `PeriodComparison` and `commonLimits_of_periodComparison` do not apply.
  - Obligation: define the (H) family with h k x = 𝐡_k(x), orbit k x = x·k; prove `LocalMetricRatios`, the smoothed identity (15.1) and `SmoothedBound`; then prove `BumpError F (deepFilter C) id (comparisonMean H)` with index = 1. That single statement feeds both existing theorems. The compact version follows from `tendsto_deepFilter_of_compact`.

Checked: `deepFilter C` (`TranslationRanges.lean:15`) is the paper's range ⟨L,t⟩→∞ for all nonzero L ∈ Eff(X). `comparisonMean` = β/index·∫ matches (4.4). i_U = 1 in (H), since X*_F(H) is torsion-free and X*(G)=0. Ψ̄=1. Each D_j is a nonzero effective class, so t_j→∞.

### Theorem 16.1 — upper bounds on spherical orbits
Status: no Lean. No manuscript defect found.

Obligations. Connected case: (16.1) from 13.1, 13.3 and (3.1); then the exponential integral over {t ∈ Eff^∨, ⟨M,t⟩ ≤ R}, which is elementary and independent of the geometry (good early Lean target). Disconnected case: commutativity of π_0(H_V); twists W_ξ; the count (16.5); (16.6)–(16.7); character coordinates (16.8); local estimates; Mertens.
Riskiest: uniformity in ξ of the global constant ρ_{X_ξ}, i.e. (16.7), together with the local estimates at ramified places.

Checked and found consistent:
- a_Y as a maximum on the slice; b_Y = dim F_Y agrees with [LST, Def. 4.11]. At most b_Y rays of a simplex have ⟨−K_Y,r_i⟩ = a_Y, so the log exponent is b_Y − 1.
- π_0 commutative: single open B-orbit in W; B_u∩H_V is connected; the quotient embeds in a torus.
- Twist count: H¹(I_v,A)=Hom(I_v,A) factors through procyclic tame inertia, giving c_1 = #π_0(H_V).
- [CLZ, Thm 1.1] (arXiv:2510.02309v2, page image read): |κ(χ)| ≪ (log D_K)^{χ̃(1)−⟨χ,1⟩}, unconditional, χ̃ induced to Q, D_K for K itself. So the exponent [F:Q]χ(1)−⟨χ,1⟩ and the separate case |d|=1 are right.
- Final exponent: rank ≤ m_0, plus m_1 = [F:Q]m_0, plus ⌈[F:Q]c_2⌉. (The factor [F:Q] in the Mertens bound is not sharp but is valid.)
- No circularity: 16.1 uses 13.1–13.3 and §3, not Theorem 1.

Not checked: [Wlo] functoriality for smooth morphisms at source.

### Proposition 17.1 — exceptional set
Status: no Lean. No manuscript defect found.

Obligations: define a, b, F-thin maps and Z_0–Z_3; B_+(−K_X) and its invariance; Z_L∩U(F)=∅; the boundary sum; input Theorem 1 for (H).
Riskiest: [LST, Thm 5.7] as a literature input. It depends on the MMP and boundedness.

Checked and found consistent with [LST] (arXiv:1805.10580v3):
- Def. 5.1 and Thm 5.7 (X geometrically uniruled, geometrically integral, smooth projective; L big and nef; characteristic 0).
- For adjoint rigid pairs LST state Z_0 = B_+(L) and Z_3 = ∅. LST's extra condition in Z_2, that f(Y) meets π^{-1}(W°), is automatic because W is a point.
- LST set a = b = ∞ for nef non-big f^*L. The paper instead puts such images in B_+, and that inclusion is correct, so the union is the same.
- Hilbert property: [Bo, Prop. 1.1] covers connected linear groups over Hilbertian fields. G_z connected makes F(U) algebraically closed in F(G), so covers stay integral of the same degree.
- V→V̄→X is not dominant, hence thin. d_Y ≤ dim Y < n puts V(F) in Z_1 whenever (a_Y,b_Y) ≥ (1,𝖻).

### Corollary 17.2 — saturation criterion
Status: no Lean. No defect found.
Obligation: M_V = M_U ∩ C^⊥ (literature), then saturated ⇒ image of B∩H_V in the torus is connected ⇒ H_V connected. The last two steps are short algebra.
Checked: [GH, Prop. 3.1] (arXiv:1312.2940v2) states M_0 = M ∩ C^⊥, attributed to [Kno91, Thm 6.3]. SO_3\SL_3 has non-saturated weights, so the hypothesis is a real restriction.


### Cross-cutting manuscript finding

- **[F-5] The case H = G is formally allowed in (H) and makes Theorem 1 false** (minor; manuscript)
  - Paper: TeX 241–256 (case (H)) and Theorem 1, TeX 324–331.
  - Lean: `CountingData.b_pos` (`Specialization.lean:22`) excludes it; row `geometry` says "rank at least one".
  - Issue: H = G is connected reductive and [G,G] = G is spherical in G. Then X is a point, 𝖻 = 0, Σ_X = ∅ and α(X) = 0, but N(B) = 1 for large B.
  - Correction: add "dim U > 0" (equivalently H ≠ G) to case (H). Sections 16–17 already say "positive dimension" for orbits. The same remark applies to the trivial group in (S) and (G).

### Sphericity table (TeX 3815–3874)
Checked with exact linear algebra mod 1000003 at a random g, testing 𝔟 + Ad(g^{-1})𝔩 = 𝔤:
- SL_n/SO_n (n=2..6) and SL_4/Sp_4, SL_6/Sp_6: open.
- SL_p×SL_q and S(GL_p×GL_q) for p<q, p≤3, q≤4: open.
- SL_2×SL_2 ⊂ SL_4: rank 14/15. SL_3×SL_3 ⊂ SL_6: rank 34/35. So p=q fails by exactly one, as stated. (A rank deficit at one random g is strong evidence, and the paper's determinant argument proves it.)
- Stabilizer dimension p+(q−p)(q−p+1)/2−1 and orbit dimension 2pq: confirmed for all p≤q with p≤3, q≤4.
- n≥3 in the SO_n row is needed: SO_2 is a torus with trivial derived group.
- [BrP, Prop. 2.3] is the criterion for [H,H] spherical in the *journal* numbering. In the current arXiv version (1109.6777) it is Prop. 2.2, and 2.3 is a different statement. The paper cites the journal, so no change is needed; a register row should name the version.

### Citations read at source
GO 1.1, 1.7, 4.6, 6.5, 7.1–7.4, A.1.2 (arXiv v3); CTX 2.10, 3.1–3.3; LST 2.1, 4.1, 4.10–4.11, 4.26, 5.1, 5.7; CLZ 1.1; Bo 1.1; GH 3.1; BrP 2.3 (journal). The paper's description of [GO, Thm 1.1] is accurate for the asymptotic form, which GO state for G simply connected. [GO, A.1.2] does give the stated equivalence, for connected H. GO and CTX were read in arXiv versions; agreement with the published numbering was not checked.

Not read: Kottwitz, Sansuc, Kaletha, Chernousov, Włodarczyk, Knop, Perrin, KKV, Zhang, Wieser, ELMW.

## Theorem (V₀), Lemma A.1 and §§18–22: Theorem 18.1, Corollary 18.2, Remark 18.3, Corollary 18.4, Lemmas 19.1–19.2, Lemma 20.1, Definitions 21.1–21.2, Theorem 21.3, Corollary 21.4, Lemma 22.1

**Readers.** Auditor G (Opus). Lead checked G-1, G-2, G-6, G-7 and G-8 against the register, the Lean types and the TeX, and checked the description of the manuscript and of `docs/Sources.md` in G-3. The comparison with the external formal statement, the description of its repository and the numerical test are single reader. They rest on fetched digests of those pages and not on the raw files.

**Lead note on G-3.** The paper does disclose the dependence: the introduction says that case (G) uses (V₀) and that (S) and (H) do not, and the bibliography describes [56] as a Lean formalization. The finding is that neither the abstract nor Theorem 1 carries the condition, and that `docs/Sources.md` does not repeat the caveat about statement fidelity. Of all external inputs seen in this audit, this is the one on which most depends.

Scope: TeX 5093–5984 and 10129–10241. The use of (V0) in §26 and §27 (TeX 6280–6485, 7886–8000) was read only to trace dependence and applicability. Register and Lean read at the audit worktree. No build was run.

How external sources were read:
- [56]/[75]: pages fetched from `github.com/openai/math` at `d8a83e95f278` (challenge file, `Vojta/Main.lean`, CONTENTS.md entry 383, `lean/docs/383.md`) and from `math.mit.edu/~drew/vojta`. The fetch tool returns a digest, not the raw file. The signature and definitions below were cross-checked over several separate queries, but not read byte for byte.
- [V] (Vojta, CIME notes): text extracted from the author's PDF. Conjectures 22.5, 24.1, 24.3 and Remark 26.8 were read directly.


### Theorem (V0) — canonical height inequality on rational points
Status: Lean coverage none. Rows `v0` (paper, open) and `vojta` (literature) have no Lean declaration. No Lean file mentions the inequality.

Proves: nothing. Assumes: nothing yet, because no consumer exists (see G-1).

#### The external input
| Item | In the source | As used by the paper | Match |
|---|---|---|---|
| Declaration | `OAI.NumberTheory.Vojta.truncated_height_inequality`, described as Theorem A in `Main.lean` | TeX 10132–10143 | yes |
| Ground field | any number field K | F | yes |
| Variety | X smooth, proper, integral over K | smooth projective geometrically integral | yes, source is more general |
| Divisor | ideal sheaf with étale-local normal crossings; empty product of parameters allowed | D = ∅ (unit ideal) | yes |
| Line bundle | big: n^d ≤ C·h⁰(Lⁿ) for infinitely many n, d = dim X | very ample | yes, by the Hilbert polynomial |
| Degree | r ≥ 1 fixed, [F(x):K] ≤ r, minimal field of definition | r = 1, F(x) = F | yes |
| Exceptional set | ∃ proper closed Z ⊇ supp D, chosen before the two heights | E_V before the metrics | yes |
| Constant | after Z and the heights, before the point and its field | O(1) may depend on metrics | yes |
| Inequality | h_{K+D} ≤ log&#124;disc&#124;/[F′:ℚ] + N + ε h_A + C, each coefficient 1 or ε | h_K ≤ ε h_L + O(1) | yes: N = 0 for D = ∅, discriminant constant for F′ = F |
| Height | (1/[F:ℚ])(Σ_w ord_w(e) log Nw − Σ_v mult(v) log‖e‖_v) | same formula, TeX 10209–10217 | yes, sign and complex multiplicity agree |

Sign check by hand: for O(1) on Pⁿ with e dual to x₀ the formula gives Σ log max|x_i|, the usual positive height.

Publication status: a Lean proof in a repository of machine-generated manuscripts which its own README calls raw research data. I found no refereed publication of it, in a limited search. Unconditional as a formal theorem: [75] reports only `propext`, `Classical.choice`, `Quot.sound` and agreement of several kernels. [75] also says explicitly that whether the formal statements say what the papers claim is not settled by its checks.

[V, Conjecture 22.5(b)] is correctly cited. It is over k-rational points, with heights relative to k, for X smooth projective, D normal crossings and A ample, and Z depends only on X, D, A, ε. Taking D = 0 gives (V0). The bounded-degree versions are Conjectures 24.1(b) and 24.3(b).

#### Dependence and circularity
Chain read in the TeX: [56] Thm A → Lemma A.1 → (V0) → Lemma 26.2 (6338–6368) → Prop. 26.3 → Thm 23.1 (6380) → Prop. 27.1 (6404) → (21.2) → hypothesis of Thm 21.3 → Theorems 1 and 2 in (G) (7993–8000).

- Results that depend on (V0): Lemma 26.2, Prop. 26.3, Thm 23.1, Prop. 27.1, and Theorems 1 and 2 in (G) when the quotient is not compact and the variety is not the one of Example 36.1.
- Results that do not: Theorem 18.1 and its corollaries, §§19–20, Lemma 22.1, Theorem 21.3 itself (it takes (21.2) as hypothesis), Corollary 21.4, Prop. 36.2, all of (S) and (H).
- Circularity: none found. (V0) is an external input. Its formal source reportedly depends only on the three standard axioms, so it assumes nothing from this paper. §§28–35 use only (21.2); a search of the cross-references there finds none to Lemma 26.2, Prop. 26.3, Thm 23.1 or Prop. 27.1 outside the final proof at 7993. §28 cites the argument of Lemma 23.2 (`lemm:atom`), which does not use (V0). The remark at 7983 that counting recovers the dual cone is a converse and is not used.

Applicability in Lemma 26.2, checked: the component is geometrically integral because its rational points are dense. The resolution is smooth projective and fixed before x_*. The very ample bundle and its constant are fixed before ε. Lower bound 2 log x_* − O(1) against upper bound log x_* + O(1) contradicts density off E_V. So (V0) is used with the right quantifiers.

Findings:

- **[G-1] Theorems 1 and 2 do not depend on (V0) in the register** (major; register, circularity/dependence)
  - Paper: TeX 313–316 and 7993–8000.
  - Lean: none. Rows `theorem1` (Dependencies.tsv line 231), `theorem2` (230), `cusp-general` (234), `v0` (233), `vojta` (232), `period-comparison` (270).
  - Issue: no row has `cusp-general` in its `requires` field, and only `cusp-general` requires `v0`. The transitive closures of `theorem1` (1103 rows), `theorem2` (1107) and `period-comparison` (895) contain none of `v0`, `vojta`, `cusp-general`. In (G), `Manin.PeriodComparison` (GroupFamily.lean:60), as used in `commonLimits_of_periodComparison` (FromGroup.lean:38) for compact sets in the interior of the dual cone, is the comparison (4.7) in hypothesis (2) of Prop. 4.3. The paper gets that from Theorem 21.3, whose hypothesis is (21.2). So a dependency query today reports the general (G) case as free of the height inequality. AGENTS.md line 16 asks for exactly this separation by case.
  - Correction: split `theorem1` and `theorem2` by case. Add a row for Theorem 21.3 with `PeriodComparison` in (G) as its output. Add three alternative inputs to it: `cusp-general` (needs `v0`), `cusp-compact` (Cor. 21.4, no `v0`), `cusp-example` (Prop. 36.2, no `v0`).

- **[G-2] The row `cusp-general` lists (V0) as its only input** (major; register, missing identification)
  - Paper: TeX 5986–6485.
  - Lean: none. Row `cusp-general`.
  - Issue: Prop. 27.1 also uses Lemma 19.1 (weights of residual boxes, TeX 6445), Step 1 of Thm 18.1 (nonzero minor classes, 6393), Lemma 22.1 (minima against index, end of the proof) and Lemma 23.2. Through Theorem 23.1 it uses Lemmas 24.1–24.2, Lemma 25.1, Prop. 25.2, and the simultaneous resolution (Lemma 26.1, [Wlo]), plus Lang–Weil and [GL] bounds. Recording only `v0` makes proving (V0) look like the whole remaining task.
  - Correction: one open row per numbered result of §§22–27, with `cusp-general` requiring all of them. Lemma 26.1 (integrality of the differentials on a resolution) feeding Prop. 25.2 looks like the riskiest of these.

- **[G-3] The general semisimple case rests on an unrefereed formal source whose statement fidelity its verifier does not certify** (major; citation gap)
  - Paper: abstract (TeX 226–230), Theorem 1 (324–331), 313–316, 5115–5119, 10129–10148.
  - Lean: `vojta`; docs/Sources.md.
  - Issue: the abstract and Theorem 1 state (G) without qualification. The introduction does disclose the use of (V0), but not that the source is a machine-generated formal proof. docs/Sources.md reports the kernel replay but omits the caveat in [75] that statement fidelity is a separate question. The reading in the table above supplies that comparison for this one theorem, at digest level. The external proof targets Lean 4.34.1, this project uses 4.19.0, so it cannot be imported now.
  - Correction: in docs/Sources.md add the caveat and the comparison table. In the project keep (V0) as a visible hypothesis of the general (G) theorem, never as an axiom and never in (S), (H), Cor. 21.4 or Prop. 36.2. Suggested manuscript edit: say in Theorem 1 or directly after it that (G) in general depends on [56, Theorem A].

- **[G-4] No Lean statement of (V0) exists, so its form is not fixed** (minor; missing identification)
  - Paper: TeX 5122–5135.
  - Lean: none. Row `v0`.
  - Obligation: define the proposition with this quantifier order, for each number field F:
    for all X smooth projective geometrically integral over F, L very ample, ε > 0, there is a closed E ≠ X such that for all adelic metrics on K_X and L there is C with h_K(x) ≤ ε·h_L(x) + C for all x ∈ X(F) outside E. Heights are logarithmic and relative to F (that is, [F:ℚ] times absolute).
    Lemma 26.2 uses one fixed pair of metrics, so the weaker order "metrics, then E" would also suffice there. If that weaker form is adopted, the docs should say so. The needed objects (canonical bundle of a scheme, adelic metrics, heights) are not defined in the project for general X. This is the riskiest step.

Checked and found consistent:
- Every row of the table; the sign, the normalization and the discriminant term.
- Trivial cases: P¹ (h_K = −2h), elliptic curves (h_K = O(1)), and dim X = 0 (E empty).
- The dependency path in docs/Sources.md lines 42–55 agrees with the TeX.

Not checked:
- The external proof itself, its manuscript PDF, and [AAC] beyond its report page (its `Statement` is a conjunction of two definitions I did not read).
- Raw bytes of the challenge file, hence the line numbers 161–183 and 252–262 quoted in the paper.


### Lemma A.1 — from bounded degree to relative heights
Status: Lean coverage none. Related row `v0` (open); no row of its own.

Proves: nothing. Assumes: nothing.

Findings:

- **[G-5] Lemma A.1 needs its own decomposition** (minor; register)
  - Paper: TeX 10171–10241.
  - Lean: none; `v0`.
  - Obligations, in order:
    1. The unit ideal has normal crossings, and its `count` is zero (the closure of the empty set is empty).
    2. Existence of a log canonical bundle for D = ∅. The source picks it with `Classical.epsilon`, falling back to the unit bundle if no witness exists. So one must prove that Ω¹ is locally free of constant rank, that (O_X, 1) represents the divisor, and that the Weil predicate is invariant under isomorphism. TeX 10182–10185 gives the geometry but does not mention the choice.
    3. Very ample implies big in the source's sense.
    4. A proper model over all of O_F exists for each of K_X and L (closure in a product of projective spaces; O(1,−1) for a difference). A counting model exists.
    5. The chosen heights satisfy the Weil predicate with one constant for all points and all fields of definition. The paper gets constant zero by taking e with stalk coordinate one. This is the step to do most carefully.
    6. For x ∈ X(F) the minimal field is F itself (in the source, the bottom intermediate field of an algebraic closure, so a transport is needed).
    7. Multiplication by [F:ℚ] turns ε h_L^abs into ε h_L and the discriminant term into log|d_F|.
    8. Changing an adelic metric on X(F) costs O(1) and leaves E unchanged.
  - Correction: split `v0` into rows for 1–8, or at least separate the metric comparison (5, 8) from the geometry (1–4, 6).

No defect found in the manuscript proof.

Checked and found consistent: the statement transcribed at 10150–10169 agrees with the source on every point in the table above; passing to a larger field is compatible with the degree normalization; ε is not rescaled by [F:ℚ].

Not checked: nothing further.


### Theorem 18.1 — the effective cone in (G)
Status: Lean coverage none. Row `generators` (paper, open, tag "§1, Thm 18.1") is narrower.

Proves: nothing. The Lean consumers take consequences as hypotheses: `hgen` (cone in the closure of finitely many nonnegative combinations) and `hp` (a functional nonnegative on the generators) in `commonLimits_of_periodComparison`, FromGroup.lean:38.

Findings:

- **[G-6] The row `generators` does not contain the part of Theorem 18.1 that links admissible boxes to the dual cone** (major; missing identification)
  - Paper: TeX 5217–5232, Definition 21.1 (5802–5826), 6393–6401, and 7950–7991.
  - Lean: `PeriodComparison` is required on compact subsets of `interior (dualRegion C)`; rows `generators`, `period-comparison`.
  - Issue: Definition 21.1 and (21.2) are stated with the forms in (18.4), that is, on Λ_ad. The Lean comparison is stated on the interior of the dual of the effective cone. Two different inclusions are needed:
    (a) Eff(X)^∨ ⊆ Λ_ad (Step 1, easy: each C(w) is effective) turns an interior direction into positive margins for every form.
    (b) Λ_ad ⊆ Eff(X)^∨ (Steps 2–4, hard: Kempf, Ramanan–Ramanathan) gives finite generation and the support bound.
    `generators` records only finiteness and positivity.
  - Obligation: add two rows, (a) as an input to `cusp-general`/Theorem 21.3, and (b) as the input to `generators` in (G). For (a) the statement is: for every factor i and every proper nonzero F-subspace W of Lie(G_i), Σ_j(σ_j(W) − r·e_j/d_i) D_j is effective and nonzero.

Decomposition of (b), riskiest first: existence of an optimal cocharacter defined over F (Kempf); semistability of the lowest component under M; the character ξ is a positive combination of the δ_{Q′}; the valuation comparison with y = pk.

No defect found in the manuscript proof.

Checked and found consistent:
- pole_j(w) = σ_j(W) − r c_j from A_j = s^{c_j}Ad(g) and the Smith form.
- Direction of actions: (v·g)·h = v·(gh) for evaluation at 1; right invariance of the boundary is what Step 1 needs.
- Sign in Steps 2–4: for p = λ(t), both ξ and every δ_{Q′} with Q′ ⊇ P_λ have positive order, and (18.6) follows with the stated sign.
- P³ with PGL₂: c = 1, σ(W) from the standard matrix is 1, coefficient 2·1 − 1 = 1 ≥ 0. Example 36.1 gives coefficient −1 for the distinguished line, agreeing with TeX 8236.

Not checked: [Kempf], [RRflag] at the source; Prop. 1.1, used for boundary representatives.


### Corollary 18.2 — two-sided compactifications
Status: Lean coverage none; no row.
Proves: nothing. Assumes: nothing.

No defect found. The obligation is: if positive order of w·g at D held, it would hold for the span of all w·a, and the determinant of that representation would vanish on D while being the trivial character. This needs left invariance of each geometric boundary component (G connected).

Checked and found consistent: (w·a)·g = w·(ag), so left translation is the right symmetry; semisimplicity gives determinant one.

Not checked: nothing further.


### Remark 18.3 — computing the cone
Status: Lean coverage none; no row. Not used in any proof I read.

No defect found. Averaging over Galois maps Eff(X over F̄) onto Eff(X) rationally, which is what the last sentence needs.

Checked and found consistent: the averaging statement above. Not checked: effectivity of the kernel computation.


### Corollary 18.4 — standard matrices for PGL_m
Status: Lean coverage none; no row.
Proves: nothing. Assumes: nothing.

No defect found. This is elementary linear algebra over a discrete valuation ring and would be a cheap test of the definitions of σ_j.

Obligation: for A primitive over a DVR with k = ord det A, and W an r-plane, the order of det(W)^m ⊗ det(F^m)^{−r} under g⁻¹ is −mσ^st + rk.

Checked and found consistent:
- det on Hom(F^m/W, W) is det(h_W)^m det(h)^{−r}; the right action inverts it, as printed.
- m = 2: σ^st = k − e, so 2σ^st − k = k − 2e, as in the proof.
- At most one F-line per boundary component can have a negative coefficient, since the reduction must have rank one.

Not checked: nothing further.


### Lemma 19.1 — squarefree products of ideal norms
Status: headline conditional theorem `Manin.unitary_scalar` (UnitaryScalar.lean:30), with positivity in `unitary_scalar_pos` (:23).

Proves: for a finite family of number fields K_i, nonzero ideals q_i whose prime support is exactly the primes over S, any interval convention inside [1,2] and every tuple of narrow classes, the number of tuples with squarefree product of norms, divided by ∏X_i, tends to ∏ρ(q_i)(b_i − a_i) · ∏_{p∉S}(1 + n_p/p)∏_i ζ_{K_i,p}(1)⁻¹ as all X_i → ∞ independently. Uniformity over classes: `unitary_vary_classes`.

Assumes: `NarrowGRS (q_i)` in degree ≥ 2 (literature). For positivity only: 0 < `fullZetaResidue (K_i)` in degree ≥ 2 (literature). Degree one is proved.

Comparison with the paper: same statement. ρ_j(𝔫) in (19.1) equals `unitaryRayDensity` by `unitary_ray_residue`. n_p counts labels separately in both. The paper's single modulus 𝔫 becomes one ideal per field, which is more general.

Findings:

- **[G-7] Positivity of the zeta residue is an unregistered assumption in the §19 theorems** (minor; register)
  - Paper: TeX 5496–5497 ("positive number").
  - Lean: hypothesis `hp` in UnitaryScalar.lean:15, also UnitaryTupleBound.lean:32 (as `h`), UnitaryDivRatio.lean:12, UnitaryDivWeights.lean:13, UnitaryResidual.lean:13, UnitaryStrips.lean:14, UnitaryRayCount.lean:115. Rows `unitary-scalar-pos`, `unitary-ray-density`.
  - Issue: the closures of `unitary-scalar-pos` and `unitary-ray-density` contain no open or literature row, so they look unconditional. The rows do depend on positivity of the residue. The repository already derives it from a registered input: `big_residue_pos` (BigArithmeticLaw.lean) from `OrdinaryZetaPole`.
  - Correction: add `ordinary-zeta` to those rows, and supply `hp` by `big_residue_pos` at the point of use.

- **[G-8] The crosswalk reports no Lean work on Lemmas 19.1 and 19.2** (minor; register)
  - Lean: docs/InventoryCoverage.md lines 61–62 (count 0); row `unitary-scalar` (Dependencies.tsv line 2781) has source "§19" though its description says Lemma 19.1.
  - Issue: the crosswalk matches the source field only. Nothing outside §19 requires `unitary-scalar`, and no application row names Lemma 19.1, so its use in Prop. 27.1, Theorem 33.1 and Prop. 35.1 is not recorded either. The prefix `unitary-` on these rows is unrelated to unitary groups.
  - Correction: set the source of `unitary-scalar`, `unitary-scalar-pos` and `unitary-vary-classes` to "Lemma 19.1", and those of the prescription, ratio, strip and enlarged-box rows to "(19.3)" or "Lemma 19.2". Make `cusp-general` and the future Theorem 21.3 row require them.

Checked and found consistent:
- Constant, by a small computation: fields ℚ and ℚ(i), S = {2}, class 1 mod 4 in ℚ, N = 4000, intervals [1,2]. Count 870332, prediction 872579.5, ratio 0.997.
- Error exponent 1 − 1/([F:ℚ] n_j) in (19.1) is 1 − 1/[F_j:ℚ].
- The divisibility weight (19.3) is `unitary_div_weights`; the bound O(1 + ν log B) is `unitary_log_weight`. Both match the text.

Not checked: [GRS, Theorem 1] at the source (belongs to Lemma 3.3).


### Lemma 19.2 — marked prime windows
Status: partial. Ingredients only; no theorem states part (1) or part (2).

Proves (all under `NarrowGRS`, most with `hp`):
- ratio of normalizations after division: `unitary_ratio`, `unitary_ratio_prior`;
- endpoint strips, mass Cδ + o(1): `unitary_strip_relative`;
- mass of enlarged divided boxes: `unitary_enlarged_bound`, `unitary_enlarged_unused`;
- window counts and reciprocal sums under `UnitaryChebotarev`: `unitary_split_window_ratio`, `unitary_split_window_mass`;
- primes with trivial class under `UnitaryArtin`: `unitary_marking_primes`.

Still missing: the marked measure, its density ϑ, both moments, the forgetting and reinsertion identities, the two domination bounds and the growing-list version. docs/ArithmeticQueue.md items A50–A56 describe these; no progress entry for them exists on this branch.

Findings: none beyond G-8.

Riskiest obligation: the second moment of ϑ for a growing list, uniformly, including the extra term from a repeated divisor in one window, and prior divisions.

No defect found in the manuscript proof.

Checked and found consistent:
- E(ϑ) = 1 + o(1) and E(ϑ²) ≤ (1+o(1))∏(1 + 1/m(W)).
- On 𝒰 each retained mark costs at most 2/m(W), so the constant is 2^h.
- The measure υ: inserting 1 ≤ 2x_W/p_W produces exactly the displayed factor x_W m(I_W)/m(W), and its total mass is bounded because Σ_I m(I) = m(W).

Not checked: [TZ, (1.2)] and the reciprocity reference at the source.


### Lemma 20.1 — characters at retained contacts
Status: Lean coverage none; no row with this tag (searched source tags §20, Lemma 20.1, (20.*)).
Proves: nothing. Assumes: nothing.

No defect found.

Obligations:
1. At a retained contact, χ_v(g_v) = χ_j(𝔭). This needs Step 3 of Lemma 3.2 and one fixed sign convention relating the residue, the uniformizer and reciprocity. The sign is the riskiest part.
2. Two lifts differ by a class in Ш¹, which lies in Br_e(X), so residues agree.
3. All χ_j are principal exactly when the lift lies in Br_e(X), by (18.2).

Checked and found consistent: 2 and 3; also #𝒜_X = β(X)/s_G.

Not checked: [LTT, Theorem 2.9 and (2.12)] and [Sansuc] at the source.


### Definitions 21.1 and 21.2 — admissible boxes and depth
Status: Lean coverage none. A search of `Manin/*.lean` for admissible boxes, successive minima, parabolics and cusp depth finds no related definition. (`Manin.admissible` in SliceAdmissible.lean is a different notion.)

No defect found.

Obligations: definitions must keep ζ, classes, intervals, exceptional cosets and level fixed while scales vary, and (21.2) must be uniform in admissible scales. λ_i must be shown Γ_s-stable. Only finitely many distinct forms occur, which needs 0 ≤ σ_j(W) ≤ e_j.

Checked and found consistent:
- The frame identity: (1, g_fin) is represented by z = Y₀, and z → zγ is the correct ambiguity for Ad(g) acting on Λ_{i,s}.
- Depth is positive when a short vector exists.

Not checked: nothing further.


### Theorem 21.3 — counting from sublinear depth
Status: Lean coverage none. Related row `cusp-general` is its hypothesis, not its proof. `period-comparison` is its intended output in (G) but is not linked to it (G-1).

Proves: nothing. Assumes: nothing.

Findings: covered by G-1 and G-6.

Obligation: from (21.2), prove `Manin.PeriodComparison` for compact sets in the interior of the dual cone with mean `comparisonMean`. This is §§28–35 entire. A natural split: Theorem 33.1, then the box equidistribution of Prop. 34.1, then Prop. 35.1.

Checked and found consistent: no use of (V0) in the proof; the bound on sup_t of the smoothed sums, hypothesis (1) of Prop. 4.3, comes from volume estimates and boundedness, not from (21.2).

Not checked: the proofs in §§28–34, outside my assignment.


### Corollary 21.4 — anisotropic factors
Status: Lean coverage none; no row.
Proves: nothing. Assumes: nothing.

No defect found. Independent of (V0): compactness bounds λ_i below, so depth is bounded and (21.2) is trivial.

Obligations: compactness of [G] for F-anisotropic factors (Borel–Harish-Chandra, Mostow–Tamagawa) as a literature row; positivity and continuity of λ_i on the quotient; the simplex volume.

Checked and found consistent: the formula for α with dt = i_G⁻¹∏dt_j. For a quaternion form of PGL₂ in P³: b = 1, i_G = 2, κ = 2, so α = 1/4, the value for P³. The analogous computation reproduces 1/12 for Example 36.1 with effective generators of weight 4 and 3.

Not checked: nothing further.


### Lemma 22.1 — frame minima and the boundary lattice
Status: Lean coverage none; no row.
Proves: nothing. Assumes: nothing.

No defect found.

Obligations: the lattice for λ_i(x) is F^d ∩ Ad(g_fin)∏O_w^d; an integer of house ≪ 𝓘^{1/(d[F:ℚ])} multiplies it into M; Minkowski's second theorem over F. A text search of a Mathlib v4.19.0 checkout for successive minima finds nothing, so the second theorem needs its own proof or a literature row ([Cassels, VIII.4.3, Theorem V]).

Checked and found consistent:
- Index 𝓘 = ∏p^{d c_j}, so the multiplying ideal has norm 𝓘^{1/d}.
- Product of minima ≍ 𝓘^{1/[F:ℚ]}.
- The consequence used at 6478: −log λ_i ≤ (d−1)max g_r/[F:ℚ] + O(1) follows from both parts with that sign.

Not checked: [Cassels] at the source.

## §§23–28: Theorem 23.1, Lemma 23.2, Lemmas 24.1–24.2, Lemma 25.1, Proposition 25.2, Lemmas 26.1–26.2, Propositions 26.3 and 27.1, Definition 28.1, Theorem 28.2, Corollary 28.3

**Readers.** Auditor H (Opus). Lead checked H-1 and H-2 against the register, checked in the TeX that (V₀) is applied only in Lemma 26.2, and followed the implication in H-3, the exponents in the proof of Lemma 26.2 and the deduction of Theorem 23.1 from Proposition 26.3. The other proof checks below are single reader. H-1 extends G-2.

**Lead note on H-3.** The implication is correct. In the form needed: if K_X is big, some positive multiple of K_X is the sum of an ample and an effective divisor, so h_K ≥ c·h_L − O(1) off a proper closed set for some c > 0, and (V₀) with ε < c bounds h_L there. This measures the strength of the input. It is not evidence against it. The lead corrected the sign of E in the text of H-3 below.

Sources read: TeX 5094–5135 ((V0)), 5178–5230 (minor orders, (18.2) slopes, Thm 18.1 Step 1), 5460–5530 (§19), 5662–5700 (§20), 5799–6010 (§§21–22), 6010–6770 in full, 6930–6962 and 7430–7470 (where §28 is used), 7990–8000 (where §§23–27 are used), Appendix A (10125–10235).
Lean/register search: every `Manin/*.lean` (1115 files) and `docs/*.md`, grepped for labels, key words (Vojta, successive minima, Grassmannian, Plücker, Minkowski, Lang–Weil, Walsh, Bezout, resolution, depth, gap, regular) and §23–28 numbers, plus `Dependencies.tsv` and `Inventory.tsv`.

**Lean coverage for every result below: none.** No declaration formalizes or states any of Thm 23.1 through Cor 28.3. The one related register row is `cusp-general` (Dependencies.tsv:234, status open, lean `-`, requires `v0`). `docs/InventoryCoverage.md:69–81` records "No dedicated application row" for all 13 results, which is accurate. So nothing below separates "Lean proves" from "Lean assumes". The findings are register findings and manuscript checks, followed by proof obligations for a future formalization.


### Theorem 23.1: averaged large-gap estimate (6027–6044)
Status: Lean coverage none.
Proof in the paper: Lemma 24.2 applied to the closed set of Prop 26.3, then (23.6) (sheet weights) and domination. Depends on (V0) only through Lemma 26.2.

Quantifier order as the proof supports it: ∀ c, γ, local system (F̃, 𝒴, 𝖠) ∃ ε_*, C, X₀ ∀ x_* ≥ X₀ ∀ M₀ with 𝔦₀ ≤ x_*^c ∀ wt_𝔭 ≤ c_dom·smooth: LHS ≤ C c_dom x_*^{-ε_*}.
- The closed set of Prop 26.3 is built from all backgrounds at once: the Zariski closure covers all M₀ and all x_* ≥ X₀. So X₀ and C are uniform in M₀. ✓
- The proof gives ε_* < θ/(4k). Here k depends on c through 𝖼₀ = d_F(d²c + (1+m_𝒴)N₀), so ε_* depends on (c, γ). That is consistent with "for fixed c, γ".

Findings: no defect found in the deduction. Checked in detail:
- Mass bookkeeping. m₀ ≍ x_*^{-1}·(1/M_*)·Σ_𝔭 smooth(retained), because the per-prime total weight in (23.6) is ≍ p^{-1}. Then LHS ≤ c_dom·M_*·m₀·log x_*. With m₀^k ≪ N_θ^{-1/4}√log x_* ≍ x_*^{-θ/4}√log x_*, this gives LHS ≪ x_*^{-θ/(4k)+o(1)}. ✓
- Discarded charts cost (log x_*/x_*)·π(2x_*)·O(1/x_*) = O(x_*^{-1}). ✓

### Lemma 23.2: plane heights and fixed planes (6050–6061)
Status: none.
Checked:
- Retained planes have h(W) ≤ d_F r(c + 𝗆 + 1) log x_* + O(1), because M ⊃ 𝔦₀p^𝗆 𝒪^d. ✓
- Second claim, reconstructed:
  - Take the basis with an identity r×r minor. Once denominators are excluded it is integral and saturated, because the identity minor forces saturation.
  - A minor f(s,y) = Σ_{j≥m} c_j(y)s^j with s = p·unit has ord_p f = m exactly when c_m(y) is a unit. So σ_𝔭 = σ once one minimizing minor has a unit leading coefficient.
  - c_m lies in a fixed finite span, with coefficients that are polynomials in Plücker ratios of height O(log H).
  - Exclude the denominators and the numerator of one coefficient, together with a fixed evaluation minor. Then c̄_m ≢ 0 on 𝒴_{F_p}. Bounded degree and Lang–Weil give O(1/p).
  - No defect. The proof needs two point-count facts: #Z(F_p) ≪ p^{m−1} for bounded degree, and #𝒴(F_p) ≫ p^m uniformly at good p. The second requires geometric irreducibility of the reduction. Both are standard, and the paper's citation of [LW] and [GL, Thm 11.1] covers them. The register has `gl-projective` (Dependencies.tsv:825) for GL Thm 11.1.

### Lemma 24.1: one and two positions (6129–6137)
Status: none.
Checked:
- |t−t'| < N_θ < x_* ≤ p forces distinct primes.
- CRT over a box of side x_*^{N₀}, with N₀ = 2a₊+4 and joint modulus ≤ (2x_*)^{2a₊}, gives relative error O(x_*^{-4}). ✓
- The mass of ν_{Ξ,t} is ≤ (N₀+1)[F̃:ℚ]/M_* < 1: there are at most N₀+1 primes ≥ x_* dividing s_t ≤ 2x_*^{N₀}, and at most e_𝒴 rational sheets, each of weight 1/e_𝒴. ✓
- Within one position the same p can occur twice. The lemma is not claimed there, and Lemma 24.2 treats equal positions trivially. ✓

### Lemma 24.2: product measures on subvarieties of dimension ≤ 2k−1 (6149–6160)
Status: none.
Checked:
- (24.3): equal positions ≤ 1/N_θ. Distinct positions that are congruent mod q: ≤ N_θ²/q pairs. Equal planes: ≤ sup ν({W})·m₀ ≪ x_*^{-1} by (24.1). Distinct planes: O_{c,θ}(1) bad q among ≫ Q₀/log Q₀, since q ≥ x_*^{θ/2} and the cross-minor norms are x_*^{O(1)}. ✓
- (24.2) from (24.3): √(2Q₀)·(Av‖μ‖₂²)^{1/2}. The terms are N_θ^{1/4−1/2} = N_θ^{-1/4} and Q₀^{-1/2}√log x_* = N_θ^{-1/4}√log x_*, plus a negligible x_*^{-1/2} term. ✓
- Using the average over q is legitimate because ρ^{⊗k}(𝒲) ≤ μ_q^{⊗k}(𝒲_{F_q}) holds for every q.
- Induction: the locus Z of fibres of dimension ≥ 2 satisfies dim Z ≤ dim 𝒲 − 2 ≤ 2(k−1)−1. Fibres of dimension ≤ 1 have μ(𝒲_y) ≤ (#𝒲_y(F_q))^{1/2}‖μ‖₂ ≪ √q‖μ‖₂. ✓
- The lower bound follows from the power-mean inequality and the ≍ in Lemma 24.1. ✓

No defect found.

### Lemma 25.1: tangent norm across a gap (6206–6210)
Status: none.
Checked the rounding argument:
- The lift u' ∉ W satisfies |u'| ≤ C‖φ(v_a)‖_quot + O(dμ_r).
- Then |u'| ≥ μ_{r+1}, since otherwise v₁,…,v_r,u' would be r+1 independent vectors shorter than μ_{r+1}.
- So ‖φ‖ ≥ ‖φ(v_a)‖/|v_a| ≫ μ_{r+1}/μ_r ≥ x_*^{γ/d_F}.

The factor d_F in g_r = d_F log(μ_{r+1}/μ_r) matches the exponent γ/d_F. ✓

### Proposition 25.2: tangent comparison on a resolution (6232–6254)
Status: none.
Checked signs and normalizations against (25.1), log covol(𝒱_x) = h_{det 𝒱^∨}(x) + O(1):
- On P¹ at x = [1:a], the generator of Hom(L∩ℤ², ℤ²/(L∩ℤ²)) has operator norm ≍ H^{-2}. So log covol T_x = −2h(x), which is h_{𝒪(−2)} = h_{K_{P¹}}, matching T_{P¹} = 𝒪(2) and the term −2Σh(e_j). ✓
- The kernel part is covol ≥ λ₁^n/C_n (Minkowski I), with n = d_F(dim−l). That gives (dim−l)γ log x_* − O(1). ✓
- The quotient part: de_J is injective with bounded norm and bounded denominators N, so covol(Q) ≥ ‖de_J‖^{-n}N^{-n}covol(⊕T lines). ✓
- l ≤ a and h ≥ 0 give the stated (dim−a) form.
- Constants are uniform because there are finitely many coordinate choices J.

No defect found.

### Lemma 26.1: simultaneous resolution (6305–6312)
Status: none.
Checked:
- det C_i = s^{𝗆 n_V}·N_{V/U}(u(s,y)) at s = α+t_i ≠ 0. Also u(α+t_i, y) ≡ u(0, y) is a unit on every sheet when ord_p(α+t_i) = 1. So contributing tuples lie in 𝒫°. ✓
- C_i is not invertible over ℤ_p, since p | det C_i. Integrality at the mark still holds, because the resolved graph makes C_i^{-1}(W_i⊗F^{n_V}) a morphism on W̃, and it spreads out over ℤ[1/N] with p ≥ x_* ≫ N. ✓
- The first block of the ℤ_p × R splitting transports H_{ℤ_p^d}(𝖠^{-1}W) to H_{M_v}(W). ✓
- Passing from A₀𝒪^d to M₀ costs a bounded denominator, by (25.2). ✓
- Citation [Wło, Thms 1.0.2–1.0.3]: **not checked.** The PDF came back as binary and no text extractor is available here. The application only needs a projective resolution that is an isomorphism over a dense open of the graph closure. Any Hironaka-type theorem gives that.

### Lemma 26.2: the dimension bound; (V0) enters here (6337–6347)
Status: none. This is the only place (V0) is used. TeX 5114–5117 says the same, and the use at 7997 agrees.
Checked:
- Noetherian stabilization of the tail closures.
- Density of the tail in each component off the others. W_α irreducible and not inside ∪_{β≠α}W_β forces W_α ⊂ closure(tail ∩ W_α∖others).
- Geometric integrality from density of F-points. ✓
- Exponents:
  - dim W ≥ 2k and a = k₀+k give dim − a ≥ k − k₀.
  - (26.1) gives h_K ≥ [(k−k₀)γ − 2𝖼₀ − 2d_F kθ] log x_* − O(1) > 2 log x_* − O(1).
  - The upper bound is ε(𝖼_{W̃} log x_* + O(1)) + O(1) < log x_* + O(1) when ε < 1/(1+𝖼_{W̃}).
  - Order of choices: W (so W̃), then 𝖼_{W̃}, then ε, then E_V. ✓ Not circular.
- The parameter constraints can be met. With θ < γ/(8d_F), any k > 4(2 + 2𝖼₀ + k₀γ)/(3γ) works. The stated hypothesis k > k₀ is implied by the third inequality.
- (26.1) cost check: A₀ entries have house ≤ μ_d(M₀) ≤ 𝔦₀ ≤ x_*^c, and α, z ≤ x_*^{N₀}, t_i ≤ x_*^θ. Each relative height h([1:a]) ≤ d_F log⁺ house(a). This matches 𝖼₀ + d_F kθ. ✓
- The hypotheses of (V0) (smooth, projective, geometrically integral, L very ample, metrics fixed) hold for W̃. ✓

- **[H-3] (V0) has Bombieri–Lang strength; the (G) route through `cusp-general` rests entirely on it** (note (major for any claim that the general case is unconditional); citation gap; VERIFIED (logical implication); source content NOT checked)
  - Paper: 5114–5135 ((V0)), 10129–10235 (Lemma A.1), 6364–6367 (the application).
  - Lean: none. Rows `v0` (Dependencies.tsv:233, open) and `vojta` (232, literature).
  - Issue: Let X be of general type, so K_X is big and K_X is numerically cL + E with c > 0 and E effective. Then (V0) with ε < c gives c·h_L ≤ ε·h_L + O(1) off Bs ∪ E_V. So h_L is bounded off a proper closed set, and by Northcott X(F) is not Zariski dense. (V0) therefore implies the Bombieri–Lang conjecture for rational points. The only sources cited for it are [OA] (a Lean development), [Su] (a verification report) and [AAC]. None is peer-reviewed. Appendix A itself notes that the challenge file's proof is a placeholder and the implementation is in a separate module.
  - Obligation: keep `cusp-general` conditional on `v0` in every status statement. The rank-one blowup (Prop 36.2) and the anisotropic case (Cor 21.4) do not depend on it. Inside this section the statement actually needed is weaker: (V0) for the finitely many resolutions W̃ that Lemma 26.2 produces.

### Proposition 26.3 (6370–6375)
Status: none. The projection 𝒫 → S^k is proper because 𝒫 is projective, so the image is closed with dim ≤ 2k−1. ✓ No defect.

### Proposition 27.1: power saving for the cusp depth (6404–6415)
Status: none.
Checked:
- (27.2): log covol(W∩M) = h(W) + Σσ_𝔭(W) log p + O(1), using (25.1) for the tautological bundle (sign as in 25.2) and the index Π p^{σ_𝔭}. The bound rA ≤ (r/d) log 𝔦 − (r(d−r)/d) g_r follows from rA + (d−r)C = log 𝔦 + O(1) and C − A ≥ g_r. ✓
- (27.3) follows using Σ_p σ_{j(p)} log p = l_W + (r/d) log 𝔦 + O(1). ✓
- The margin l_W ≥ ζ log B holds. The linear form is Σ_j pole_j(w)x_j, since r𝗆_j/d = rc_j. It is nonzero because its class is nonzero (Thm 18.1 Step 1), so admissibility (Def 21.1) applies. ✓
- Deletion thresholds. Deficient primes have product ≥ B^{ζ/𝗆_max − o(1)} ≥ B^{4δ}. In case 2, P < B^{2δ} and 2δ𝗆_max < ε/d_F give μ_r(M') < μ_{r+1}(M'), so W_r(M) = W_r(M') is fixed by the residual data. ✓
- Case 1 applies Thm 23.1 with M₀ = M' and c = O(1/δ). The gap coefficient γ is εζ/2 because p ≤ 2B^{1/ζ}. ✓
- Case 2 product: Σ_{p|E} p^{-1/2} ≪ √(log B) gives B^{o(1)}. ✓
- The final step from (22.1) gives −log λ_i ≤ (d−1) max g_r/d_F + O(1). ✓
- Bad contact primes (bounded in number) contribute O(1) to (27.3) with either sign, and this is absorbed. ✓

Inherited quantifiers: ∀ε ∃δ₀, C, B₀, uniform over admissible scales. C and B₀ are ineffective through Thm 23.1. No defect found.
Not checked: the domination of ω_{j,𝔭}, restricted to a chart, by the smooth measure. This rests on (20.1) and the §22 chart identification, and is hypothesis c_dom of Thm 23.1. I take it from §§20/22 as stated.

### Definition 28.1, Theorem 28.2, Corollary 28.3 (6565–6740)
Status: none. **These results are not on the `cusp-general` path.** They feed Theorem 21.3 via §31 (7430–7470). So they are needed even on the (V0)-free routes (Cor 21.4, Prop 36.2).
Checked in Thm 28.2:
- h_p: |h_p|_ι ≤ R², with denominators N₁p^{𝖼₁}. That gives a list of size R̂_k^{O(1)}, and the O(1) does not depend on 𝖼_sep.
- Bézout on distinct translates, with recursion cost R̂_k^{O(1) − 3𝖼_sep/4} ≤ R_⋆^{-1}.
- The place ℓ is fixed, because the state representatives c_𝔰 come from the finite set 𝒮_fin (5721–5735). So there are boundedly many classes.
- The first congruence kernel is torsion-free for odd unramified ℓ. (1+ℓ^aA)^ℓ has order a+1: the extra terms have order ≥ min(2a+1, 3a, ℓa) ≥ a+2 for a ≥ 1 and ℓ ≥ 3, including ℓ = 3.
- If Lie(closure Γ) is an ideal, Ad(Γ) is trivial on the complementary ideal, so span Ad(Γ) ⊉ Ad(G).
- Nested spans: n²+1 subspaces of End 𝔤 that all contain the identity must include two equal consecutive ones. A_k is an algebra, and a subspace containing the identity that is stable under T ↦ Ad(g^{-1})T contains Ad(G).
- Pole test. The clause "p ≪ (R R̂_k)^{O(1)}" uses only the archimedean size and the integrality of u·h_p^{-1} away from v. The p-power denominators of h_p sit only at v, where the vector lies in 𝔭_v. So the bound is correct, though that step is compressed in the text.
- Cost R_⋆^{-1+o(1)} ≤ R_⋆^{-3/4}. Summing over components gives R₁^{o(1)−3/4} ≤ R₁^{-1/2}.

Checked in Cor 28.3:
- log #choices ≍ C(l+n,n)·Q/log B ≍ Q^{n+1}/log(B)^{2n+1}.
- log #evaluation lists ≪ (Q/log Q)·log(B)^{-2n-4}·Q^n·log Q.
- Value bound O(Q/log B), using l log R ≤ l log B.
- Hits: ≥ log(B)^{-3/4}Q/log Q primes, so log-norm ≫ Q/log(B)^{3/4}.
- The family has total degree O(l)·R₁^{o(1)} = R₁^{o(1)}.
- In the §31 use, the density hypothesis log(B)^{-2n-4} follows from q^{-δ} and Q ≥ exp(log(B)^α). ✓

No defect found. Citation [Walsh, §3, Lemma 3.3, (3.8)]: **not checked** at the source. The argument as written is a self-contained pigeonhole (Siegel-type) argument and does not need the cited statement.


### Register findings (proposals only; no files edited)

- **[H-1] `cusp-general` lists only `v0` as required; the §§23–27 route has many unregistered prerequisites** (major; register)
  - Paper: 6010–6485. Path: Thm 23.1 ← {Lem 23.2, Lem 24.1, Lem 24.2, Prop 26.3 ← Lem 26.2 ← {Prop 25.2 ← Lem 25.1, Lem 26.1, (V0)}}. Prop 27.1 ← {Thm 23.1, Lem 23.2, Lem 22.1, Thm 18.1 Step 1, Lem 19.1, (20.1)/§22 chart domination}.
  - Lean: Dependencies.tsv:234 `cusp-general`, requires `v0`. `docs/Sources.md:43–45` gives the chain as "(V0) → Lemma 26.2 → Proposition 26.3 → Theorem 23.1 → Proposition 27.1 → (21.2)" and omits 23.2, 24.1, 24.2, 25.1, 25.2 and 26.1.
  - Issue: the register makes (21.2) look one step away from (V0). In fact the path contains 10 unformalized internal results and 4 internal dependencies from earlier sections (Lem 22.1, Thm 18.1 Step 1, Lem 19.1, the §20/§22 domination). It also uses several literature inputs: resolution [Wło]; Lang–Weil/[GL Thm 11.1] (existing row `gl-projective`); the covolume–height identity (25.1) [Pey]; Minkowski I and II [Cassels]; Chebotarev/PNT for split primes in [Q₀, 2Q₀]; Bézout.
  - Proposed rows (ids illustrative), each `paper/open`: `avg-one-prime` (Thm 23.1), `fixed-plane` (23.2), `progression-two` (24.1), `progression-escape` (24.2), `tangent-gap` (25.1), `tangent-compare` (25.2, requires a literature row `covol-height`), `sim-resolution` (26.1, requires a literature row `wlodarczyk`), `dim-bound` (26.2, requires v0, tangent-compare, sim-resolution, fixed-plane), `lowdim` (26.3), `initial-depth` (27.1). Then change `cusp-general` to require `initial-depth`.

- **[H-2] §28 (Def 28.1, Thm 28.2, Cor 28.3) and Theorem 21.3 itself have no register row** (minor; register)
  - Paper: 6565–6740, used at 7465. Theorem 21.3 is at 5875–5889.
  - Lean: no rows. InventoryCoverage.md:66 and 79–81.
  - Issue: the (V0)-free routes that `docs/Sources.md:49–53` describes still pass through Theorem 21.3 and hence through §§28–31. The register currently has no way to record that dependency.
  - Proposal: add `frame-escape` (Thm 28.2) and `block-escape` (Cor 28.3, requires frame-escape and a literature row `walsh` if kept), required by a new `frame-criterion` row for Thm 21.3. The `cusp-general`, `cusp-compact` (Cor 21.4) and `rankone` (Prop 36.2) rows would then feed its premise (21.2).

### Proof obligations and riskiest steps (for a future formalization)
1. **Riskiest: Lemma 26.1 + Prop 25.2.** There must be a projective resolution W̃ of each component such that, for every contributing tuple in the isomorphism locus, the tangent lattice at x̃ maps with uniformly bounded denominator m_* into H_{M_i}(W_i) at every finite place. At the marked place this rests on good reduction of the fixed models at p ≥ x_* and the integral splitting 𝒪(V)_z⊗ℤ_p ≅ ℤ_p × R. It also needs (25.1) for T_{W̃} with a uniform O(1). Suggested Lean statement: given a morphism of smooth projective O_F[1/N]-models, the differential maps x^*T into (1/m)·x^*T' at every finite place, for all x ∈ W̃(F).
2. (V0) on W̃: the content of row `v0`. See H-3.
3. Lemma 24.2: uniform point counts for fibres of dimension ≤ 1 of a fixed 𝒲 over F_q for all large q, and the fibre-dimension stratification.
4. Lemma 23.2: uniform #𝒴(F_p) ≍ p^{m_𝒴} and #Z(F_p) ≪ p^{m_𝒴−1} for bounded degree, with the explicit prime exclusion E(W) ≤ H^{O(1)}.
5. Prop 27.1: the purely arithmetic parts ((27.2), (27.3), the deletion combinatorics, the Euler-product bound) are elementary. They could be formalized now as conditional statements with Thm 23.1 and Lem 23.2 as premises.
- A caution for any such conditional Lean theorem: a premise of the form "∀ admissible boxes, wt(max g_r ≥ ε log B) ≪ B^{-δ₀}" would restate Prop 27.1. The legitimate premise is Thm 23.1, with its quantifier order as given above, or Prop 26.3's dimension bound.

### Checked and found consistent
- Every exponent chain in 23.1, 24.2, 26.2 and 27.1 (computations above).
- Signs in (25.1) and (26.1): the P¹ example and the tautological bundle on Gr.
- The d_F normalizations of g_r, of the heights relative to F, and of Minkowski in real dimension d_F·rank.
- Quantifier order and uniformity in M₀, x_*, the prime and admissible scales.
- No step in §§23–28 uses a later numbered result. 23.1 cites 26.3 forward in the text, but the logic runs 23.2, 25.x, 26.1, (V0) → 26.2 → 26.3 → 23.1, with no cycle. §28 uses only §§18–20 and (23.2)-style arguments.
- The domination of Thm 23.1 by (23.6) sheet weights, and Lang–Weil lower bounds at good p.

### Not checked
- [Wło] Thms 1.0.2–1.0.3 and [Walsh] §3 at the source (PDF unreadable in this environment).
- [OA], [Su] and [AAC], the sources for (V0). That belongs to row `v0`.
- The §20/§22 identification of normalized contact measures with the smooth chart measure (hypothesis c_dom). Also Lemma 22.1 and Thm 18.1 Step 1 beyond the facts used here.
- That regularity (Def 28.1) holds on the relevant set in §31, where it is supplied by Lemma `reduction` at 7438.

## §§29–35: Proposition 29.1, Lemma 30.1, Proposition 30.2, Corollary 30.3, Lemmas 31.1–31.2, Proposition 32.1, Corollary 32.2, Remark 32.3, Theorem 33.1, Lemma 33.2, Propositions 34.1 and 35.1, Remark 35.2

**Readers.** Auditor I (Opus). Lead checked I-1, I-2 and I-10 against the register, the Lean types and the TeX. I-1 overlaps A-3 and G-1. I-7, I-12, the source comparisons and the numerical tests are single reader.

**Lead correction to I-2.** The nine rows named there are the main ones. By the lead's count, 26 of the 82 rows tagged §32–§34 occur in no `requires` field.

Sources read: TeX 4979–5915, 6389–8023, plus 900–935, 1690–1760, 1835–1900 for normalisations. Lean: all 20 `Unitary*.lean` files carrying §32–§34 tags (statements), `GroupFamily.lean`, `GroupHeight.lean`. Hand check of every displayed exponent, and three small numerical tests (described where used). No Lean or Lake was run.

**Overall coverage.** None of the 14 numbered statements has a Lean statement, and none has an open register row. What exists is 82 checked rows tagged §32 (5), §33 (69), §34 (8): parameter arithmetic, prime windows, dyadic weights and round sums. They formalise hypotheses and numerical errors around Prop. 32.1, Lemma 33.2, Thm 33.1 and Prop. 34.1, not those results.

### Cross-cutting findings

- **[I-1] Theorems 1 and 2 do not depend, in the register, on the semisimple input they need** (major; register / restated conclusion)
  - Paper: Thm 21.3 (TeX 5875–5889) is proved by Thm 33.1 → Prop. 34.1 → Prop. 35.1 and "Conclusion" (7950–7991); its hypothesis (21.2) comes from Prop. 27.1 via Thm (V_0) (7993–8000).
  - Lean: `GroupFamily.lean:61`, `Manin.PeriodComparison`; rows `period-comparison`, `cusp-general`, `v0`, `theorem1`, `theorem2`.
  - Issue: `PeriodComparison` asserts ∫ periodize Γ f · φ(ξ) · ψ(u − t_i) dν − mean φ ψ (t_i) → 0. This is the paper's S_{t,ϱ} = S_t^ad + o(1) (TeX 7970–7976), i.e. the whole output of §§18–35 in case (G), taken as a hypothesis. The open row `period-comparison` lists only `levels, group-height, adelic-data` as requirements. The dependency closures contain neither `v0` nor `cusp-general`, and nothing consumes `cusp-general`. Closing every row in the recorded closure would therefore leave no trace of Vojta's inequality, the Hecke estimate or the cusp bootstrap.
  - Correction: make `period-comparison` require a new row `frame-criterion` (Thm 21.3), and add paper rows for 28.2, 28.3, 29.1, 30.1–30.3, 31.1, 31.2, 32.1, 33.1, 34.1, 35.1 in the order given under "Dependency order" below. Wire `cusp-general` (and a separate compact case, Cor. 21.4, which does not need `v0`) into `frame-criterion`.

- **[I-2] The checked §32–§34 rows stop before the theorems and have no consumer** (minor; register)
  - Lean/register: `unitary-marked-rounds`, `unitary-final-mesh`, `unitary-list-cost`, `unitary-frame-scale`, `unitary-round-error`, `unitary-endpoint-round`, `unitary-endpoint-vanish`, `unitary-slot-margins`, `unitary-full-contact` occur in no `requires` field.
  - Issue: `docs/InventoryCoverage.md` lines 82–95 give "No dedicated application row | 0" for all 14 items. This is right by its source-tag rule, but it hides both the 82 related rows and the missing open applications.
  - Correction: when the rows of [I-1] are added, list these rows as requirements of `cusp-bootstrap` (33.1), `hecke-comparison` (32.1) and `frames` (34.1).

**Dependency order / circularity.** I extracted every `\ref` in lines 6487–8023. The only forward references are two to §34, as the place where a parameter choice is used; they are not logical inputs. Order: 28.2, 28.3 → (29.1, 30.1 → 30.2, 30.3, 31.1 → 31.2) → 32.1 → 33.2 → 33.1 → 34.1 → 35.1 → conclusion of 21.3. §§28–34 cite Thm 21.3 only as motivation or to say what has been proved. **No circular dependency found.**

### Proposition 29.1 — Convolution at a fixed prime power
Status: Lean coverage none (searched Bourgain, Gamburd, Gowers, flatten, quasirandom, representation multiplicity).
Proves: nothing. Assumes: nothing (not stated).

- **[I-3] Proof obligations** (note; decomposition)
  - Paper: TeX 6773–6917. Lean: none; register: none.
  - Obligations: (a) a complex irrep of G_b nontrivial on G_b^+ has dimension ≥ (q−1)/2; (b) ‖(1−P)(φ1*φ2*φ3)‖_∞ ≤ (2|G|/(q−1))^{1/2} ∏‖φ_i‖_2; (c) lifting: Σ symmetric, 1 ∈ Σ, |red Σ| ≥ q^{n−1/6} ⇒ G_b^+ ⊂ Σ^{l_b} with l_b independent of q; (d) ℓ²-flattening as literature; (e) pairing and the final triple product.
  - Riskiest: (c). It needs integral split models, simplicity of the reduced Lie algebras for large q, and the q-th power computation in G(Z/q²). (b) is self-contained and could be done now.
  - Statement caveat: the l_b, N_b, "q sufficiently large" quantifiers must be N_b first, then q, then arbitrary probability measures μ_i. N_b must not depend on the μ_i, since §33 fixes β_*, γ from N_b.

Checked and found consistent:
- Exponents. In (c) the error is q^{n/2−1/2−3(n−1/6)/2} = q^{−n−1/4}. In (e), (q^{1/12}|G|^{−1/2})³(2|G|/(q−1))^{1/2} ≍ q^{−1/4}/|G|. kδ > nb/2 suffices, as |G_b| ≍ q^{nb}.
- Flattening contradiction: |Σ^l| ≤ 16K^{cl}q^{−1/6}|G|, with K^{cl} = q^{2δcl} < q^{1/12}.
- α^∨(t) scales the root parameter by t²; unit-square orbits on nontrivial characters of Z/q^b have size ≥ (q−1)/2.
- Σ_t Ad(x_α(t))ξ = 0 for degrees < q−1; (m−1)-fold differences leave m! t Ψ_m; commutators of layers 1, k land in layer k+1.
- Breuillard arXiv:1407.3158 Lemma 3.8 and Def. 4.2 read: K ≥ 2, ν any probability measure, conclusion ν*ν^{−1}(x) ≥ 1/(K^R|A|) on A and |A| ≤ K^R/‖ν‖². The paper's use matches (υ is symmetric, K = q^{2δ} > 2).
- Gowers arXiv:0710.3877, Lemma 3.2 and the start of its proof, read: the multiplicity argument matches. Gowers assumes no small nontrivial representations at all; the paper correctly restricts to ker(P).

### Lemma 30.1 — Refinement of partitions
Status: Lean coverage none.

No defect found. Checked: the count of u_k in [re^{−t}, re^{−t/2}] is ≥ t/(2h) − 1 ≥ t/(4h) because h ≤ t/4; r ≤ 1 puts the interval in (0,1]; 1 − e^{−t/2} ≫ h. Numerical test (1500 random partitions, 0.2 ≤ t ≤ 5): the largest t·wt/Σ_k(E'−E) was 0.29.
- **[I-4] Obligation** (note; decomposition: for a finite positive-weight Ω, partitions P' ≤ P and t > 0, prove t·wt(p' > e^t p) ≤ C Σ_{k≥0}(E_{u_k}(P') − E_{u_k}(P)) with absolute C. Include summability: terms are ≤ min(1, m u_k). Elementary; a good first target. TeX 7026–7056; Lean none.)

### Proposition 30.2 — Residue weights under refinement
Status: Lean coverage of the statement none. Related: the multiplicities (1+T)^{b'−b−1} appear in `UnitaryCost.lean:23` and `UnitaryLists.lean:86`, as a number only.

No defect found. Checked:
- n_{b,b'} = (1+T)^{b'−b−1} (recursion computed for T ≤ 4, gaps ≤ 5).
- Relabelling: conditional on r_b = a, F_b is P_a. P_{a+1} and the later integers determine F_b^+, because K_b carries the state, list a+1 carries H_b modulo each later modulus and each later auxiliary modulus, and h_{b+1},… are integral there.
- Telescoping gives min(1,mu)/T, and the sum over k is ≪ log(2m)/h. The constant depends on nblocks, as stated.
- **[I-5] Obligation (riskiest step: the relabelling)** (note; decomposition)
  - Paper TeX 7061–7101; Lean none.
  - State it abstractly: finite independent blocks with laws w_b, a deterministic insertion rule satisfying (30.1), T independent copies of each list, r_b uniform on {0..T−1}. Prove E_u(F_b^+) − E_u(F_b) ≤ T^{−1}Σ_a(E_u(P_{a+1}) − E_u(P_a)). No group theory is needed beyond "h_b depends on (W_b, state, H_{b−1} mod n_b)".

### Corollary 30.3 — Domination
Status: Lean coverage none. No defect found. Checked the chain rule in reverse order, μ_b = ν_b off Ω_b when m_b° ≥ q^{−δ'}, normalised ν_b satisfies (29.1) since δ+δ' < 1/12, and |Ω_b| ≤ q^{n−δ}. Obligation: a short corollary of the record model in [I-5].

### Lemma 31.1 — Representatives and cusp volume
Status: Lean coverage none.
- **[I-6] Obligations** (note; decomposition)
  - Paper TeX 7155–7216; Lean none.
  - (a) N_i = π(G̃_i(A)) is normal and acts transitively on the i-th fibre [H_i]; (b) Borel's fundamental set as literature; (c) λ_i ≫ e^{−cΣ_i} and λ_i ≪ e^{−Σ_i}; (d) the Haar density on K·M·A·U. Riskiest: (b)+(d), with the adelic-to-real identification (20.2) and inversion z ↔ z^{−1}.

Checked and found consistent: in frame coordinates g = k m a u d, the density is ∏α(a)^{m_α} (small when α(a) is small), so the sign after inversion is right; full support of the highest relative root gives θ(a) ≪ e^{−Σ}; {λ<r} forces Σ ≥ c^{−1}log(1/r) − O(1). Orr arXiv:1609.01315 §2.B and Theorem 2.2 read: for any Siegel triple, G(R) = Γ·C·S with C ⊂ G(Q) finite, for reductive Q-groups. This is what is used.

### Lemma 31.2 — Hecke estimate at a split prime
Status: Lean coverage none.
- **[I-7] The highest root is asserted, not shown, to be usable in GMO's system S_v** (minor; citation gap; QUESTION)
  - Paper: TeX 7314–7316, "The highest root pairs positively … and can be used in the strongly orthogonal system."
  - Issue: GMO §3.1 fixes S_v as a maximal strongly orthogonal system "in the sense of [40]" (Oh). The bound ξ_w ≪ q^{−1/4} needs η_v(λ) = ∏_{α∈S_v}|α| ≥ q for every nonzero dominant λ, so S_v must contain, or dominate, the highest root. I did not read Oh's construction. I expect this to be harmless.
  - Obligation: cite the relevant statement in Oh, or prove that for a nonzero dominant cocharacter of a split simple simply connected group the GMO product is ≥ q.
- **[I-8] Pin the edition of GMO in any register row** (note; citation)
  - The citations (Theorems 3.22, 3.27, Def. 3.20) match the published Ann. Sci. ÉNS text, which I read. In arXiv v5 the same items are Theorems 3.20, 3.25 and Def. 3.18. The bibliography states "numbering as in arXiv" for other items but is silent here.
- **[I-9] Obligations** (note; decomposition)
  - Paper TeX 7245–7358; Lean none.
  - (a) G_b^+ is transitive on K_v a K_v/K_v; (b) ‖T_{q,a}φ‖² = ∫_{U_v}⟨R(Int(a_v^{−1})u)φ_c, φ_c⟩du; (c) the integral part has mass ≤ 1/q; (d) GMO Thm 3.27 as a literature premise **over k_i, for absolutely almost simple simply connected H_i, at one fixed level W_f, with its constant independent of g, hence of q**; (e) the slice argument and Sobolev summation; (f) pointwise evaluation with multiplicity R^c; (g) the smoothed cusp indicator.
  - Riskiest: (d)+(e). A Lean premise should state GMO's theorem itself. A premise stating (31.2)–(31.4) directly would restate the lemma.

Checked and found consistent:
- q^{−1/4} → q^{−1/8} (rank-one square root, GMO Def. 3.20) → q^{−1/16} after the square root of the norm.
- GMO hypotheses: connected absolutely almost simple over the number field, any compact open W_f, smooth vectors in L²_00, anisotropic forms included. C_{v,ε} = 1 for almost all v gives uniformity in q. All are met. L²_00 is the complement of constants for simply connected groups.
- Ramification: q is completely split and prime to all fixed supports, so a_v moves an active factor of positive k_{i,w}-rank, and g_{c,v} = 1.
- Sobolev count: GMO's exponent (r+1)/2 with dim⟨Kx⟩ ≤ dim(ν)² gives dim^{4r_0}. Σ dim²≪D^{m/2} then needs 2a' > r_0 m, which 1+⌈r_0(m+1)⌉ satisfies.
- Direction of maps: frames z ↦ Γz^{−1}; insertion gives g·h_∞; derivatives act as g ↦ exp(−tA)g; left factors u g are right translations on the quotient; T_q commutes with derivatives.

### Proposition 32.1 — Comparison with a Hecke correspondence
Status: no Lean statement. Hypothesis-side arithmetic only.
Proves (Lean): prime-marginal part of (LC), `UnitaryContactWeight.lean:53` `UnitaryContactBounds`, `unitary_full_contact`, `unitary_split_contact`; cost condition (32.1), `UnitaryLists.lean:86` `unitary_list_cost`; exp(L^γ) ≤ Q and log L ≤ 2d = o(log Q), `UnitaryScalePower.lean`; R = R_1^{o(1)}, `UnitaryFrameScale.lean:16`.
Assumes: `UnitaryChebotarev` (literature, via Thorner–Zaman).

- **[I-10] (LC) is only half represented** (minor; missing identification)
  - Paper: TeX 7391–7394, wt(ω,q,c_q) = wt(ω)ξ_*(q)ξ_q(c_q).
  - Lean: the above give ξ_*(q) and the bound ≤ 2/|T|. Nothing represents the cosets c_q, their law ξ_q, or independence of (q, c_q) from ω. Remark 32.3 shows that independence, not uniform marginals, is what matters. `docs/ArithmeticProgress.md` and the header of `UnitaryMesh.lean` say this openly.
  - Obligation: define the joint law on (ω, q, c_q) as the actual product measure and prove the marginal is `unitaryContactWeight`. Restrict to F afterwards, without renormalising.
- **[I-11] Obligations** (note; decomposition)
  - Paper TeX 7412–7545; Lean none.
  - (a) discard (32.4): wt(F∩G^c) ≪ L^{−1/2}+Q^{−δ'} from Cor. 28.3, where the sets Ω_{q,a} are fixed before averaging over W_b; (b) one representative frame g' per (q, F_N), with ‖g'g^{−1}−1‖ ≪ R^{−3}; (c) (32.5); (d) the two choices of t. Riskiest: (a), for its quantifier order.

Checked and found consistent: R^N·R^{−2N−4}·R^{N+1} = R^{−3}; the inverse (Y_0 x_1⋯x_N)^{−1}c_q and the left G_b^+-action; ξ_q on several double cosets yields a convex combination T_q; the pointwise error q^{−1/4}/|G_b| sums to O(q^{−1/4})T_qφ^+; t = c_4D/(2N) gives e^{−c_4D/2}; t = (log 2Q/T)^{1/3} gives error exactly t. No lower bound on wt(F) is used.

### Corollary 32.2
Status: Lean coverage none. No defect found: 0 < t−1+e^{−t} ≤ t·min(t,1) for t > 0, so the bound is weaker than the one proved. P_{i_0}φ constant is not needed here, only e_φ = o(1).

### Remark 32.3 — Uniform marginals do not suffice
Status: Lean coverage none. No defect found; recomputed.
- By hand: wt(m ≤ u√n) ≪ u²Σ1/g; p_a ≪ (n/q+√n+q)/n ≪ 1/q (needs q² ≪ n, true since block primes lie above Q); Σv_a = 1; ϑp_a+(1−ϑΣp)v_a = 1/(q+1); v ↦ det(w,v)w/(nq) is nonzero, traceless, preserves M' and has norm ≍ |w|²/(nq) ≪ 1/q; u = L^{−1/4} gives depth ≤ ½log L+O(1) < log L = d_max, where L = log B.
- Numerically, for two block primes and q = (53,59;11) and (101,103;29), both enumerated in full, and (211,223;101), sampled 20000 times: weight of primitive shortest vectors 0.962, 0.969, 0.988; max_a q·p_a = 0.89, 0.95, 1.12; every line total equals 1/(q+1) to 1e−12; over sampled biased tuples max q·λ_1 = 0.97, 1.04, 1.05. Mean depth with independent uniform lines stayed near 1.1–1.2.
- Value for the formalisation: it is a ready regression test for [I-10]. Any Lean form of 32.1 whose hypotheses follow from marginals alone is false.

### Lemma 33.2 — Joint depth bound
Status: numerical part only.
Proves: `UnitaryEndpoint.lean:32` `unitary_endpoint_round`: (1+log(2Q)/T)/(d'/2) ≤ 2(L^{−β}+e^{−3γs}); `unitary_scale_decay`: Q^{−δ} ≤ εL^{−1/2}. Assumes: no frame weight appears anywhere.
No defect found in paper or Lean. Obligation: instantiate (32.2) at D = d'/2 once 32.1 is stated. Side conditions 1 ≤ D ≤ d_max hold, as L^{β} ≤ d' ≤ 2d(s).

### Theorem 33.1 — Improving the cusp bound
Status: no Lean statement; window geometry, grid and sums proved conditionally on `UnitaryChebotarev`.
Proves: windows with gaps 20(N+1)γ below 1/10 (`UnitaryBlocks.lean:46`), one family disjoint across all rounds (`UnitaryFixed.lean:109` `unitary_marked_rounds`), exact grid s_m = s_f with m ≤ log log L/log(1+γ) (`UnitaryGrid.lean:33`), deletion tail o(d_{k+1}), total round error → 0, half margin after two divisions per slot (`UnitaryMargins.lean:71`).
Assumes: `UnitaryChebotarev`.

- **[I-12] The induction itself is not formalised; state it without hiding the result** (major; decomposition)
  - Paper TeX 7735–7818; Lean: none for E_k, D(x), (33.2), or the residual measure υ.
  - Obligations: (a) the Lipschitz bound |D(z∖Π)−D(z)| ≤ cΣlog p; (b) the definition of E_k (depth ≤ d_k after deleting any subset of Π_k∪…∪Π_{k+h−1}) and the inclusion E_k∖E_{k+1} ⊂ ⋃_{i_0,S}{x_out test}, using (a) and `unitary_deletion_small`; (c) Lemma 19.2(2) for the marked measure with growing lists, with υ independent of the test; (d) the initial bound wt(E_0^c) = o(1) from (21.2), by a diagonal choice and the divided boxes; (e) the sum over rounds. Riskiest: (c)+(d).
  - Warning: a premise of the form "wt(E_k∖E_{k+1}) ≤ …" is the inductive step and would restate the theorem. The admissible inputs are (21.2) for **every** fixed box datum and margin, and 32.1. Using (21.2) only for the given box is insufficient, because division changes the scales and halves the margin.

Checked and found consistent:
- Table: d e^{2γs−6γs} = d e^{−4γs}; at s_f the exponent is β−4γ(1−β) = −2γ+8γ², as β = 2γ. Lean `unitary_endpoint_final` agrees.
- Cost: (1+T^N)e^{−20(N+1)γs} → 0 since 6N < 20(N+1). The top window endpoint was computed for N = 1, 3, 10, 100 and is below 0.01 in each case.
- Index reversal in Lean (block 0 = last prime, block N = manuscript block 1) is used consistently. T = ⌈e^{6γs}⌉ and the later-block range `Ioc b N` match (30.2).
- `unitaryListU` sums over the slots of all factors, not only i_0. It overestimates U_b, which is harmless for an upper bound.
- Downward use of the hypothesis: round k uses only E_k, s_0 comes from (21.2), and no later section is used. The last round is s_m = s_f, so Lemma 33.2's condition (1+γ)s ≤ s_f holds for k < m.

### Proposition 34.1 — Equidistribution of frames
Status: no Lean statement. `UnitaryFrameScale.lean:51` `unitary_final_mesh` gives prime weights on mesh cells at s_f (assumes `UnitaryChebotarev`).
No defect found. Checked: d_max = 2L^β = o(log Q); depth > L^β excluded for each of the boundedly many partial restorations; φ and ‖φ‖−φ give two-sided bounds; ψ−∫ψ = ΣP_1⋯P_{i−1}(1−P_i)ψ telescopes, each term is killed by P_i as the P_i commute, and derivatives stay bounded.
- **[I-13] Obligations** (note; decomposition: TeX 7825–7881; Lean none for the frame test. (a) the limsup inequality with order B → ∞ first, then mesh → 0; (b) the telescoping identity and the symmetric trick; (c) passing from C_c^∞ to bounded continuous tests using m_c(M_c) = 1. (b) and (c) are soft and can be proved now. Riskiest: (a), through 32.1 and Lemma 19.2(1).)

### Proposition 35.1 — Decay of the mean-zero part, and the conclusion for (G)
Status: no Lean statement. Its consequence is assumed as `PeriodComparison`; see [I-1].
No defect found. Checked: local errors O(p^{−3/2}) are summable and the cutoff is removed after B → ∞; the test on frames is Φ(G(F)(z^{−1}g_∞, c_s)) with mean Av_K(Φ) on c[g_∞]; compact subsets of the interior give a common ζ; (β/s_G)/τ(G) = β/i_G with τ(G) = i_G/s_G, matching (4.4).
- **[I-14] Obligations** (note; decomposition: TeX 7898–7976; Lean `GroupFamily.lean:61` (assumed), row `period-comparison`. Replace the single open premise by: (a) Prop. 35.1 uniformly for t/log B in compacts of the interior; (b) Fourier coefficients of Ψ_ϱ equal 1/τ(G) on A_X when ϱ is supported in the common kernel; (c) the vanishing terms for χ ∉ A_X from Prop. 3.1; (d) orthogonality (20.4). Riskiest: (a), which is where 34.1 enters.)

### Remark 35.2 — Adelic volumes
Status: Lean coverage none. No defect found.
Checked: dt = i_G^{−1}∏dt_j gives du_0 = i_G du, hence the factor i_G with dt/dκ. Example PGL_2 ⊂ P³ (i_G = 2, κ = 2 in the coordinate of D): i_G∫_Δ dt/dκ = 2·¼ = ½ = ∫_{κu≤log B}e^{κu}du/B. Cor. 21.4 then gives α = 1/(2·2) = 1/4, the value for P³. The log exponent b−1 is right because r = b and s = 0 in (G).

### Checked and found consistent (global)
- All displayed constants and exponents of §§29–35; the parameter order b → N_b → β_*, γ → δ, δ' → s; the absence of circularity.
- Breuillard, Gowers, Orr and GMO (published and arXiv) at the cited places.
- Tao arXiv:1509.05422: Section 3 is "The entropy decrement argument", so the §30 attribution points to the right section. It is only an analogy; no result is imported.

### Not checked
- Rapinchuk [Ra, Thm 2.3]: the survey could not be retrieved (HTTP 403). The use, strong approximation away from a split place, is the standard form.
- Oh's construction of S_v (see [I-7]); Murty's Chebotarev estimate; Bourgain–Gamburd directly.
- Proofs of Thm 28.2, Cor. 28.3, Lemma 19.2, Props 3.1, 4.3 and 27.1. I read their statements (and the §27–28 proofs in passing) and used them as inputs.
- Truth of `UnitaryChebotarev` as transcribed from Thorner–Zaman; Lean proofs of the 82 rows (only their statements were read).

## §§36–42: Example 36.1, Proposition 36.2, Corollary 37.1, Examples 37.2–37.4, Lemma 38.1, Corollaries 38.2, 39.1, Remark 39.2, Corollaries 40.1, 41.1, Theorem 42.1, Propositions 42.2–42.3

**Readers.** Auditor J (Opus). Lead checked J-1, J-2 and J-3 against the register closures, the coverage table and the Lean types. J-4 (absence of definitions) and the recomputed constants are single reader.

**Lead note on J-5 and J-6.** A separate reading of the introduction of alg-geom/9709010v1 confirms that it has only paragraphs 1.1–1.4, and that the authors say the coefficient can be related to arithmetic invariants but that they "decided not to pursue this". The same sentence refers to detailed expositions of the arguments in three other papers, so the gap is one of citation and not a doubt about the result. Theorem 5.6 itself was read by J only.

Line numbers are those of `Manin-tori.tex` and of commit b5ca04e. "Recomputed" means redone by hand or by script, not read off the manuscript. Sources opened: Strauch–Tschinkel MRL 1997 (pp. 273–280), Strauch–Tschinkel alg-geom/9709010v1, Takloo-Bighash–Tanimoto arXiv:1505.02317, Lehmann–Sengupta–Tanimoto arXiv:1805.10580, Colliot-Thélène–Xu arXiv:0712.1957, Zhang arXiv:2408.02325 (only the parts quoted here).

**Overall.** No Lean declaration states or specialises any of the fifteen results. Searches of `Manin/*.lean`, `Dependencies.tsv` and `docs/` by number, TeX label and keyword found two open register rows with no Lean field, both for Corollary 41.1, and nothing for the other fourteen. I found no mathematical error in the manuscript's invariants, constants or exceptional-set arguments in this range. The findings are about the register, citation support, and missing reusable Lean lemmas.

### Findings common to several results

- **[J-1] Corollary 41.1's register dependencies omit the roots that define its exponents** (major; register / missing identification)
  - Paper: 9374–9410; (a_ς', b_ς') are defined through the Bott–Samelson resolution and computed by eqn:roots (3641–3645). The proof sums coro:schubert (Corollary 12.1).
  - Lean: none. Rows `schubert-cells-geometry` and `schubert-cells-application` (Dependencies.tsv 3564–3565).
  - Issue: the rows depend on `schubert-relative-geometry` and `schubert-relative-application` (Corollary 12.2). In the recursive closure of `schubert-cells-application`, `schubert-split-application`, `schubert-coefficient-model`, `schubert-coefficients` and `schubert-word-equivariant` are all absent. Closing every prerequisite would therefore give a pair (a,b) from an unspecified functorial resolution, with no link to λ_j=⟨λ,β_j^∨⟩, κ_j=1+⟨ρ,β_j^∨⟩. The rows also inherit `nil-main` and `peyre-factors`, which the relative row needs only for its anticanonical Peyre clause; 41.1 makes no such claim.
  - Correction: make `schubert-cells-application` require `schubert-split-application` (hence `schubert-coefficient-model`) for every ς'≤ς with ℓ(ς')>0, and drop the relative rows. Otherwise add a row proving that for split G and P₀=B the invariants of Corollary 12.2 equal the Bott–Samelson ones.

- **[J-2] InventoryCoverage is stale for Corollary 41.1** (minor; register)
  - Lean: `docs/InventoryCoverage.md:107` says "No dedicated application row"; rows 3564–3565 exist. `docs/Big.md:150` correctly calls them open.
  - Correction: link both rows, keep status open and the checked count 0.

- **[J-3] No Lean lemma gives eqn:alphasimp with a general index and general weights, and none covers the non-simplicial cone of 39.1** (minor; missing identification)
  - Paper: eqn:alphaint, eqn:alphasimp (8060–8083); used in 36.1, 37.2–37.4, 38.2, 39.1 (unitary), 40.1 and the unnumbered examples. 39.1 (split) uses a cone with four rays in dimension three (9058–9076).
  - Lean: `big_simplex`, `big_simplex_of_generators` (BigSimplex.lean:64, 79) assume `dt.map e = volume`, that is, index 1. `biquad_alpha_index` (BiquadSlice.lean:18) allows index i but only the fixed height Σx_j+5y of Example 9.3.
  - Issue: neither gives 1/(i (b−1)! ∏c_k). Index 1 suffices for every simplicial α here if generators of Eff that form a Picard basis are used (as the paper does). The index is needed for vol(Δ)=1/4 in 36.1 and for Corollary 21.4.
  - Obligation: (a) if `dt.map e = (1/i)•volume` and t∈C^∨ ⇔ ∀k, 0≤t(L_k), then the slice at −K=Σc_kL_k has mass 1/(i (b−1)! ∏c_k); this follows from `big_simplex` by scaling the measure. (b) For C^∨={t₁,t₂≥0, 0≤a≤t₁+2t₂} and κ=m t₁+(2m−3)t₂, m≥5, the slice mass is (4m−3)/(2m²(2m−3)²). For (b), split into the simplicial cones on (1,0,0),(1,0,1),(0,1,0) and (1,0,1),(0,1,0),(0,1,2), in coordinates (t₁,t₂,a).

- **[J-4] The exceptional set Z_LST and the invariants a, b, d have no Lean definition** (major (scope); missing identification)
  - Paper: 37.1(3), 38.1, 38.2, 39.1, 42.3, through Section 17 (4979–5091).
  - Lean: none. There is no thin map, B₊, Iitaka dimension, or effective cone of a variety.
  - Obligation: before any of these five can be stated, define F-thin maps, B₊(L)(F), a(Y,L), b(F,Y,L), d(Y,L) and face contraction as in LST Definitions 2.1, 4.10, 4.22, 4.26 and 5.1. The paper's specialisation is faithful to LST Definition 5.1 as I read it: for L=−K_X the canonical model is a point, so the sets V and π⁻¹(W°) impose nothing and Z₀=B₊.

- **[J-5] The Peyre-constant sentence in Theorem 42.1 is announced, not proved, in the two cited papers** (minor; citation gap (manuscript))
  - Paper: 9549–9550, citing StrT Theorems 1.4–1.5 and StrTor Theorem 5.6.
  - Issue: StrT Theorem 1.5 states Θ(−K_Y)=α(Y)τ(K_Y), but p. 275 says the paper gives "an outline of the argument" and defers proofs to StrTor. StrTor Theorem 5.6 proves only a(L), b(L) and c(L)>0. Its introduction says the coefficient can be related to the arithmetic invariants "but we decided not to pursue this", referring to other papers. StrT's formula is Θ/(a(b−1)!), so its α is (b−1)! times the manuscript's α(X).
  - Correction: cite StrT Theorem 1.5 alone for the constant, state the α normalisation, and supply or cite the residue computation. In Lean, register 42.1 as literature with two separate clauses (asymptotic with c>0; identification of c). Do not use the second as proved.

- **[J-6] "StrTor, Section 1.7" does not exist in the arXiv version** (note; citation (manuscript); QUESTION)
  - Paper: 9600. The introduction of alg-geom/9709010v1 has only 1.1–1.4. I could not open the published Selecta version, so the number may be right there. Please check it.

### Example 36.1 — one-sided blowup of P³ for PGL₂
Status: no Lean. Proves: nothing. Assumes: n/a.
Findings: J-3.
Obligations: Pic(X)=Zh⊕ZD₂; D₁=2h−D₂; −K=2D₁+D₂; Eff=⟨D₂,h−D₂⟩ (directly, or through Theorem 18.1 and Corollary 18.4 with W=F(0,1)ᵗ); slice mass 1/12. Riskiest: Eff(X) from the parabolic class. A direct proof with the two nef classes h and h−D₂ is shorter than formalising the cone theorem.
Checked and found consistent:
- D₁, −K, index 2, vol Δ=1/4, α=1/(1!·4·3)=1/12. TBT §7.1 has α=1/12, with blown-up line c=d=0 (rows interchanged) and the right action.
- adj(A)(0,1)ᵗ=(−b,a)ᵗ, e₁=0, e₂=1, C_Q=D₁−D₂=2(h−D₂); the matrix of Ad(g⁻¹)w and its orders (pole 1 on D₁, zero 1 on D₂).

### Proposition 36.2 — cusp bound and constant 1/ζ(3)
Status: no Lean and no register row (docs/Sources.md:52 mentions it in prose).
Findings: none specific.
Obligations: (1) label weights: D₁ gives each of the p lines [1:t] weight 1/p, D₂ only [0:1]; (2) wt(m≤u√A)≪u²Σ_{e|a₁}e⁻¹; (3) first minimum of the adjoint lattice ≫m²/A; (4) Theorem 21.3; (5) the constant. Riskiest: (4), since (V₀) is avoided only if the whole chain behind Theorem 21.3 is available without it. Items (1)–(3) are elementary and a good first target.
Checked and found consistent:
- The sum over e, including a₂=1 and the P³ variant. Vertical vectors are excluded since a₁>u√(a₁a₂) when a₁/a₂≫B^ζ. The step D≤2log(1/u)+O(1) is right.
- Local mass (1−p⁻²)(1−p⁻³), real mass 2π², τ=12/ζ(3), N∼B log B/ζ(3). TBT Theorem 1.2 states the same leading term for the same height.
- Independent derivation: counting in the P²-fibres over P¹ and summing 1/n² over primitive (a,b) up to n⁴≤B gives (π²/6)/(ζ(2)ζ(3))=1/ζ(3).

### Corollary 37.1 — block embedding SL_{n−1}\SL_n
Status: no Lean.
Findings: J-4 for (3).
Obligations: (1) SL_n(R)-orbits on U(k) over a DVR are classified by (a,c); (2) distinct boundary divisors have distinct pairs; (3) Borel-stable divisors generate Eff; (4) κ_i=1+(n−1)(r_i+s_i); (5) Theorems 1 and 2 in case (H). Riskiest: (5), then (2), which needs formal arcs and separatedness. Item (1) is pure linear algebra and can be formalised now.
Checked and found consistent:
- Right action; x_n and y_1 have weights b_nn⁻¹ and b_11; open orbit A^{2n−3}×G_m²; the weight lattice is saturated for n≥3, so Corollary 17.2 applies.
- Hypotheses of (H): G simply connected, H=L=SL_{n−1} connected, semisimple and spherical. In (H) no normal crossings are assumed in Theorem 1.
- Colour classes Σr_iD_i, Σs_iD_i (signs checked from div x_n, div y_1).
- Orbit volume eqn:orbitvol: derived by hand, and brute force for n=3, m∈{0,1} gives 7/8 and 21/32 (mod 4), 26/27 and 208/243 (mod 3), as predicted.
- κ: quadric (1,1) gives 2n−1, incidence (1,0),(0,1) give (n,n), as adjunction requires.

### Example 37.2 — quadric yx=t² in P⁶
Status: no Lean. No defect found. Checked: pair (1,1), −K=5D, D generates Pic, α=1/5.

### Example 37.3 — incidence variety
Status: no Lean. No defect found.
Checked and found consistent:
- −K=O(3,3), α=1/9, local mass (1−p⁻⁴)(1−p⁻³), plane distance 1/r and residue factor 1/r, real mass 2π³, constant 2π³/(9ζ(3)ζ(4))=20/(πζ(3)).
- Independent derivation: counting primitive orthogonal pairs in Z⁴ by lattice-point asymptotics gives the same constant, and the uniform law of 3log H₂([x:1])/log B.
- Zhang Theorem 8.1 does treat (n,1)-splittings with length and covolume, on the closure in P^{n+1}×P^{n+1}; n=2 is this Y.

### Example 37.4 — two blowups of the quadric
Status: no Lean. Findings: J-3 (index 1 suffices).
Checked and found consistent: pairs (1,1),(0,1),(−1,1); −K=5D₁+3D₂+D₃ by the formula and by blowup discrepancies (centres of codimension 3); Eff^∨ cut by t₁≥t₃; L−D₂−2D₃ base-point free, so −K nef; α=1/180, full simplex 1/30, ratio 1/6.

### Lemma 38.1 — moving-curve criterion for Z₁
Status: no Lean. Findings: J-4.
Obligations: Eff(Y) closed; a family of curves with dominant evaluation pairs ≥0 with Eff(Y); (K_Y+aM)·C<0 for a≤1; hence a_Y>1 and d_Y≤dim Y<dim X. Riskiest: the definitions, not the argument.
Checked: M is big and nef since f is birational onto V̄ and −K_X is ample. f has no rational section over X because its image is proper. LST's Z₁ condition is d(Y)<d(X) and (a,b)_X≤(a,b)_Y, as used.

### Corollary 38.2 — symmetric ternary forms
Status: no Lean. Findings: J-4.
Obligations: smoothness of Bl(det M=t³) along the Veronese surface; −K=4D₁+3D₂; Eff=⟨D₁,D₂⟩; D₁,D₂⊂Z₁; Z∩U(F)=∅ (Proposition 17.1); Theorem 1 in (H). Riskiest: Theorem 1 with infinitely many G(F)-orbits.
Checked and found consistent:
- Chart equation a'c'−b'²=t; discrepancy 3−2=1, so −K=4L−D₂; α=1/12, b=2.
- #X(F_p) for p=3,5,7,11 is 520, 4836, 22800, 194712 = 1+2p+3p²+3p³+2p⁴+p⁵ (palindromic, Picard rank 2).
- D₁·C=−1 on the plane fibres; degree −2 on conics in D₂ (the vertex blowup is crepant, and the conics avoid it); rational vertices lift.
- The forms ⟨−a,−c,ac⟩ have determinant 1 and are anisotropic at v, so the orbits are infinite in number.
- Hypothesis (H): SO(M₀) is connected semisimple and spherical. Its weight lattice (2ω₁,2ω₂) is not saturated, and the proof correctly avoids Corollary 17.2. The transcendental class in Br(U) (Pic SO₃=Z/2) is not in Br(X), so it contributes zero in Proposition 3.1.

### Corollary 39.1 — complementary planes
Status: no Lean. Findings: J-3(b), J-4.
Obligations: as for 38.2, with P_U=X*(H) of rank one in the split case. Riskiest: the character coordinate a and its normalisation (i_U=1) in Theorem 1.
Checked and found consistent:
- D₁=L−2D₂, −K=mD₁+(2m−3)D₂, D₁ restricts to (−1,−1) on P^{m−3}×P^{m−3}, D₂ to O(−1) on P³; dim D₁=4m−9.
- Stabiliser dimension in the Borel gives orbit dimension 4(m−2), plus one on L\G because m>4.
- Eff generators and the bound c≤2min(a₁,a₂). α split=(4m−3)/(2m²(2m−3)²), confirmed for m=5,…,8 by exact triangulation. α unitary=1/(m(2m−3)). Log exponents 2 and 1.

### Remark 39.2 — sign lattice
Status: no Lean. No defect found. CTX Proposition 2.10(ii) gives Br X/Br k≅Pic H for connected H in simply connected G. This yields Br(U_F̄)=Pic(G_m×SL₂×SL_{m−2})=0, and over F directly Pic H=H¹(F,Z_sign)=Z/2. The class is ramified since H¹(F,P_X)=0.

### Corollary 40.1 — 4B/ζ(3) on P²
Status: no Lean. No defect found.
Obligation: an unconditional elementary target that needs no paper theorem. The number of [a:x:z]∈P²(Q) with az≠0 and max(|a|,|x|,|z|)³≤B on primitive representatives is ∼4B/ζ(3). It is the cheapest complete result in Part VI and a useful test of the (S) instance of `theorem1`.
Checked: direct count (2B^{1/3})³/(2ζ(3)); real mass 12; α=1/3. Hypothesis (S): the boundary is two lines with normal crossings.
Also recomputed in Section 40: κ_i=n−i+1, κ_n=1, α=2/(n(n+1)); P¹×P¹ gives 9/π² (also by direct count); Heisenberg α=1/8, real mass 2π², constant 3/(2ζ(3)) (also by direct count); the P²×Fl example (orbit coordinates, div a₁, div a₂, κ_i=1, κ₆=2, v₆=(1,0), and the polar parts of x).

### Corollary 41.1 — maximal Schubert cells
Status: two open rows, no Lean. Findings: J-1, J-2.
Obligations: (1) Bruhat decomposition of X_ς(F); (2) heights on a cell equal the pulled-back heights; (3) a finite sum of B^{a}log(B)^{b−1} asymptotics is governed by the lexicographic maximum, with constants added; (4) Corollary 12.1. Item (3) is pure analysis with no Lean yet and can be done now. Riskiest: (4), that is, Theorem 10.1.
Checked by script: s₂s₁ gives κ=λ=(2,3); s₁ gives (2,1); s₂ gives (1,1). For 4231, λ=(2,3,5,2,3), κ=(2,3,4,2,3), b=4. Exactly eight of the 19 positive-dimensional cells have pair (2,1), and they are the eight listed. The non-Q-Gorenstein cone computation is right.

### Theorem 42.1 — Strauch–Tschinkel
Status: no Lean. Findings: J-5, J-6.
Match with the source: StrTor §1.2 and Theorem 5.6 take G split, semisimple, simply connected, P an F-parabolic, T split, X smooth projective toric, η arbitrary, L in the interior of Eff(Y) (equivalently big). They give one specific metrization, a pole of order b(L) at a(L), no other pole in Re(s)>a(L)−δ, and c(L)>0. The manuscript's statement agrees. Its b(Y,L) equals their codimension of the minimal face because the cone is polyhedral. "There is a metrization" must not be strengthened to "every".

### Proposition 42.2 — extra logarithm
Status: no Lean. No defect found.
Obligations: (1) −K_Y and ampleness; (2) injectivity of (a_i,b_i,z,z')↦T̃ on a box; (3) ≫Π⁷ parameters with H≪Π⁷; (4) the polynomial-zero bound on grids; (5) ≫k³ (respectively ≫k⁵) disjoint boxes. None uses a main theorem, so the lower bound can be proved unconditionally. Riskiest: (2) with (4), i.e. dominance and recovery.
Checked: −K=6L+L₁+L₂ and 6L+2(h₁+h₂)+L₁+L₂, ranks 3 and 5; parameter count Π⁵·Π² and Π⁶·Π²·R₁²R₂²/Π; height exponents; the ranges for p_i,q_i,u_i, with q₂≥0.52k and u₂≥0.31k; box parameters 3 and 5, giving log^{b_Y}. Both orders of x₁−x₂ versus y₁−y₂ occur, so eqn:chambers fails.

### Proposition 42.3 — ordered covers
Status: no Lean. Findings: J-4.
Obligations: rk Pic(Ỹ°)=b_Y+1; boundary of Ỹ°=supp D_f; moving curves give a=1 and the face dimension; h⁰(mD_f)=1; conclusion for Z₂. Riskiest: that the boundary and ramification divisors coincide (simple vanishing of the discriminant and the codimension-three claims).
Checked: dim Y=dim Ỹ=20 for the first bundle; ranks 4 and 6; rank drop and rulings both have codimension 3; the dual of the lift bundle has negative degrees, so Γ(Ỹ°,O)=Q; LST's Z₂ condition is met with d equal and (1,b_Y+1)>(1,b_Y).

Checked and found consistent (whole range): every corollary above meets the hypotheses of the case of Theorem 1 that it invokes, namely smoothness, the (S) mixed-case normal crossings, the (H) connectedness and sphericity of L, and the (G) cusp input via Proposition 36.2.

Not checked:
- The proofs of Theorems 1, 2, 10.1, 18.1, 21.3 and Proposition 17.1, which these examples use.
- StrThesis, the published Selecta version of StrTor, Delcroix Example 3.5, Ruzzi, Chen–Fu–Li, Batyrev–Tschinkel (cubic bundles), Le Rudulier, Browning–Heath-Brown, Tanimoto–Tschinkel §§1, 4, Brion Propositions 2.2.6–7.
- No numerical count of rational points of bounded height was run. The constants in 36.2, 37.3, 40.1 and the two unnumbered rank-two examples were instead derived a second way by elementary lattice-point arguments. Those in 37.4, 38.2 and 39.1 rest on α only, with τ left symbolic as in the paper.

## Mechanical checks

**Reader.** Checker R (Sonnet, medium effort), on commit `6025062`, by text parsing and the repository's own scripts. This is a comparison of names, counts and hashes, not a mathematical judgment.

**Passed.** All 3424 Lean names in the register exist and are reachable from `Manin.lean`. The source hash of each of the 103 numbered results matches `Inventory.tsv`. `check.py --plan` and `inventory.py --tex` pass. The dependency graph has no cycle or unknown id. No `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` occurs in code.

**Findings.**

- **M-1. Stale counts in `docs/InventoryCoverage.md`.** Checked rows, stated → recounted by source tag: Corollary 3.4, 29 → 17; Lemma 4.1, 12 → 3; Lemma 4.2, 12 → 11; Proposition 4.3, 30 → 12; Lemma 8.1, 319 → 310; Theorem 10.1, 131 → 190 (and one checked data row); Proposition 11.2, 41 → 50; Corollary 12.1, 0 → 33. The differences for §§3–4 and Lemma 8.1 match rows tagged by equation or section rather than by the result. The open rows `big-fixed-application` and `schubert-split-application` are missing from the table. *Proposed change:* regenerate the table from the register and state the counting rule.
- **M-2. Checked rows outside every open paper closure.** 787 of 3390 checked rows are not upstream of any open paper row. The largest groups are Example 9.3 (217 of 221), §19 (128 of 128), §33 (69 of 69), Example 9.4 (59 of 90) and Corollary 6.4 (37 of 230). These rows may still be used in Lean. The register does not show what they are for.
- **M-3. Results without rows.** At `6025062`, 70 of the 103 results had no row tagged with their number. Rows for Corollaries 12.2 and 41.1 were added in `b5ca04e`. Lemma 4.1, Lemma 7.1 and Example 9.3 have checked rows but no open paper row, so a queue built from open paper rows will omit them.
- **M-4. Duplicate name.** `Manin.scale_pos` is declared in `Scale.lean` and again as a private theorem in `UnitaryScaleCost.lean`. This is harmless but confusing to text tools.
