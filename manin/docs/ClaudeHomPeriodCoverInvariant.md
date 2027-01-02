# The averaging step of Theorem 14.4: cover measures and the full stabilizer measure

Issue: [rtakloo/formalization#52](https://github.com/rtakloo/formalization/issues/52). Lean file: [HomPeriodCoverInvariant.lean](../Manin/HomPeriodCoverInvariant.lean). Source: [arXiv:2612.37749v1](https://arxiv.org/pdf/2612.37749v1). TeX lines refer to `Manin-tori.tex`: the period at 3955–3977, Theorem 14.4 at 4357–4373, its last paragraph at 4528–4541. Base: `61c5e44`. It continues [the averaging module](HomPeriodCoverAveraging.md).

**Is the field `full_eq` of `HomCoverMeasures` proved? Yes, when Γ π(B̃) has finite index in B, and for tests of a fixed level with finitely many classes.** In the manuscript the index is infinite in general. For that case the integral form of the identity, over Γ\B, is proved, and it gives the last step of Theorem 14.4 without a finite set of components. Theorem 14.4 itself is not proved here.

| Status | Content |
|---|---|
| Proved | `hom_pci_chart_unique`: a finite right-invariant measure on Γ\B is determined by its mass |
| Proved | `hom_pci_average`, `hom_pci_integral`: the average over Γ\B of the cover measures is the normalized measure. No condition on the index |
| Proved | `hom_pci_full_eq`: the finite case, with all weights equal to one over the index |
| Proved | `hom_pci_level`: tests of a fixed level, with the masses of the classes as weights |
| Proved | `hom_pci_degree`, `hom_pci_index`, `hom_pci_count`, `hom_pci_mass`: the multiplicity, and what happens without normalization |
| Constructed | `homPciCoverMeasures`, `homPciLevelMeasures`, `homPciCommonMeasures`: instances of `HomCoverMeasures` |
| Proved, from the limits for the covers | `hom_pci_homPeriod_tendsto`, `hom_pci_homPeriod_tendsto_finite`, `hom_pci_common_homPeriod_tendsto`: the limit of `homPeriod` |
| Open | The adelic groups, the limits for the covers (Gorodnik–Oh, nondivergence), Theorem 14.4 |

## Setting

| Lean | Role in the manuscript |
|---|---|
| `B`, `Γ` | 𝐆_z(𝔸)¹ and 𝐆_z(F) |
| `Bt`, `Γt` | 𝐋̃(𝔸) and 𝐋̃(F), for the simply connected cover of the derived group 𝐋 |
| `HomPciCover` | π : B̃ → B, measurable, with π(Γ̃) ⊆ Γ and normal image |
| `HomPciChart B Q Γ` | Q is Γ\B: a surjection q with q(a) = q(b) if and only if ba⁻¹ ∈ Γ, the right action, and the quotient σ-algebra |
| `HomPciNormalized` | μ̃ on Γ̃\B̃ and μ on Γ\B are right-invariant probability measures, and both groups have a nonzero σ-finite left-invariant measure |
| `homPciComponent … b` | ω_b, the image of μ̃ under [h] ↦ [π(h)b] |

No field relates μ̃ to μ. The kernel of π, the index of the image and the rational points that do not lift are arbitrary.

`homPciQuotient` constructs the chart on the actual quotient Γ\B for a closed subgroup of a Polish group. `hom_pci_haar` gives the left-invariant measure on a locally compact second countable group. For compact groups `hom_pci_compact_normalized` proves all of `HomPciNormalized`.

## The argument

1. **Uniqueness.** Let μ₁ and μ₂ be invariant with the same mass. The density of μ₁ with respect to μ₁ + μ₂ is invariant almost everywhere under each translation. By Fubini on Q × B it is constant along the orbit of almost every point, hence constant. Discreteness of Γ is not used. The lemma `hom_pci_unique` has the same statement for measures carried by one orbit of a group acting on Q.
2. **Dependence on b.** ω_{π(k)b} = ω_b, by right invariance of μ̃. ω_{γb} = ω_b for γ ∈ Γ: both are invariant under b⁻¹π(B̃)b and are carried by the same orbit, so they agree by step 1. The manuscript uses rational conjugation and its lift to the cover. Here the lift is not a hypothesis; normality of π(B̃) suffices. So b ↦ ω_b is a function on Γπ(B̃)\B.
3. **Average.** Right translation by a carries ω_b to ω_{ba}. So the average of ω_b over Γ\B with respect to μ is invariant of mass one, and equals μ by step 1. This is the change of variable of TeX 4537–4541. For finite index the same holds for the sum over the cosets, which translation permutes.

## Kernel and multiplicity

A normalized μ̃ absorbs the kernel. In general let d = [π⁻¹(Γ) : Γ̃] (`homPciDegree`).

- `hom_pci_degree`: d = [ker π : ker π ∩ Γ̃] · [π(B̃) ∩ Γ : π(Γ̃)]. The first factor is the kernel, the second counts rational points of the image that do not lift.
- `hom_pci_index`: [B̃ : Γ̃] · [B : Γπ(B̃)] = d · [B : Γ]. These are identities of natural numbers, with an infinite index read as 0. For the adelic groups the kernel index is in general infinite, so they are checks for the finite case only. The adelic case uses the normalized measures.
- `hom_pci_count`: for finite quotients with counting measures, ∑_c ω_c is d times the counting measure on Γ\B, where ω_c is the image of the counting measure on Γ̃\B̃.
- `hom_pci_bind`, `hom_pci_sum`: for finite invariant measures of any mass, the mass of μ̃ is a factor of the average.
- `hom_pci_mass`: if μ̃ is replaced by kμ̃ and the weights are kept, the sum is kμ. So `full_eq` holds if and only if k = 1.

## What the finite structure covers

These statements about the adelic groups are on paper.

| Stabilizer 𝐆_z | Γπ(B̃)\B | Covered by |
|---|---|---|
| Semi-simple and simply connected | One point | `homPciCoverMeasures` |
| Semi-simple, not simply connected | Compact, infinite in general. For PGL₂ it is 𝔸^×/F^×(𝔸^×)² | `homPciLevelMeasures`, for tests fixed by an open subgroup of the finite adeles. Without a level: only the integral form |
| With a central torus | Infinite in general, also at a fixed finite level, because of the archimedean directions. An example is the norm-one torus of an imaginary quadratic field | Only the integral form |

Thus a finite component set is not available for all orbits of the manuscript, and `HomCoverMeasures` is too narrow for the general case of Theorem 14.4. `hom_pci_homPeriod_tendsto` does not use it. It assumes convergence for every sequence h_i ∈ B_i, as in TeX 4532–4534, and proves the uniformity and the average. In the level form the level of h ↦ Ψ(h g_i) depends on i, and the component sets may vary with i. `hom_pci_level` is for functions on the quotient that are fixed by the level. Approximation of a general test by such functions is not in Lean, and `homPciLevelMeasures` has no example here. The theorems on `homPeriod` and the infinite-index form also have no example in this file. The reviewer applied `hom_pci_level`, `hom_pci_tendsto` (with infinite index) and `hom_pci_homPeriod_tendsto` in separate tests, which are not in the repository.

## Varying groups and charts

- `homPciAssemble` uses the disjoint union over i of the quotients as the common space. A component is a pair (i, c). No identification of different quotients is needed. Its equation `h` is an argument; the instances supply it from `hom_pci_full_eq` and `hom_pci_level`.
- `homPciCommonMeasures` uses fixed groups B̃, B and fixed spaces Q̃, Q. The subgroups, cover maps, charts and component sets vary. For stabilizers that vary as groups, use `homPciAssemble` or `hom_pci_homPeriod_tendsto`. `homPciTransport` transports a chart along a measurable equivalence Γ_i\B_i ≃ Q, which is then explicit data.
- The theorems on `homPeriod` do not require measurable sections. Measurability follows from invariance of Ψ and the quotient σ-algebra (`hom_pci_period_measurable`). `hom_pci_period_component` proves that the component at b of the period at g is the cover period at bg.

## Examples

- **Circle.** B = S¹ × F for a finite group F, Γ = {±1} × 1, B̃ = S¹, Γ̃ = 1, π(z) = (zⁿ, 1). For n ≥ 2 and F ≠ 1 the cover is not injective and not surjective (`hom_pci_circle_nontrivial`). There are |F| components of weight 1/|F| (`hom_pci_circle_full_eq`).
  - `hom_pci_circle_kernel_mass`: with a cover measure of mass n, the order of the kernel, the identity holds only for n = 1.
  - `hom_pci_circle_one_component`: one component alone does not give μ.
  - `hom_pci_circle_tendsto`: n and F vary with the index. The cover limits are proved for every choice of components, for tests that depend on both coordinates, and the sequential theorem gives the limit of the full integrals.
- **Finite group.** B = S₃ × {±1}, Γ generated by one transposition, B̃ = A₃ × {±1}, Γ̃ = 1, π(a, e) = (a, 1). Γ is not normal (`hom_pci_perm_not_normal`). There are two components, and the counting measures cover Γ\B twice (`hom_pci_perm_degree`, `hom_pci_perm_count`).

## Remaining premises for Theorem 14.4

1. **The groups.** 𝐆_z(𝔸)¹ and 𝐋̃(𝔸) as locally compact second countable groups, closed rational subgroups, the map π, and normality of its image. On paper conjugation by 𝐆_z(𝔸) lifts to 𝐋̃(𝔸).
2. **The measures.** Existence of the invariant probability measures, that is finite covolume, and the comparison with Tamagawa measure (TeX 3961–3962). Uniqueness is no longer a premise.
3. **The limits.** The hypothesis `hseq`: convergence of the simply connected periods at h_i g_i for every sequence h_i. It needs the divergence condition (TeX 4363–4366) for the translates, tightness, and [GO, Theorem 1.7(2)] with its hypotheses. It is neither proved nor checked here.
4. **The test.** Ψ is measurable, bounded, and invariant under the image of Γ_i. This holds for Ψ ∈ C_c([𝐆]).

## Proposed register and import lines

For the bootstrap integrator; no shared file was changed.

- `import Manin.HomPeriodCoverInvariant` in `Manin.lean`.
- `hom_pci_chart_unique`, `hom_pci_average`, `hom_pci_integral`, `hom_pci_full_eq`, `hom_pci_level`: checked. Premises: `HomPciCover`, `HomPciChart`, `HomPciNormalized`, and for the last two a finite system of representatives.
- `hom_pci_homPeriod_tendsto`: checked. Premises: those above for each i, and `hseq`.
- `h-period-averaging`: remains open. What is left is the application to the actual groups and the limit `h-period-go-limit`.

## Checks

- Lean 4.19.0, directly on the module under the shared lock: `lake env lean -j1 -o … -i … Manin/HomPeriodCoverInvariant.lean`. Exit code 0, no output: no errors or warnings. `HomPeriod` and `HomPeriodCoverAveraging` were first compiled from the sources of this branch.
- `#print axioms` on all 98 named declarations: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `axiom`, `native_decide` or `set_option`.
- A separate agent, which did not write the proofs, fixed its expected statements from the TeX first, compared the types and definitions, repeated the Lean check and the axiom list, and ran its own tests. Verdict: pass with corrections. The corrections concern wording only and are included; the two checks above were repeated afterwards.
- A full `lake build` and `check.py` were not run. The file adds no global instances; `hom_pci_discrete_group` is a local instance in the examples.
- [GO] is A. Gorodnik and H. Oh, with an appendix by M. Borovoi, *Rational points on homogeneous varieties and equidistribution of adelic periods*, arXiv:0803.1996v3 (18 December 2010). The independent reviewer read Theorems 1.7 and 7.2 there. This module uses neither. Their hypotheses were not checked for the manuscript groups. Uniqueness of the invariant measure is proved here, so no Haar source is needed.

