import Manin.UnitaryActualMixCover

/-! A finite reindexing step for §35. The dyadic parents form a disjoint
family. The support estimate puts every nonzero test term in one parent.
The geometric quotient and centered frame identity are separate inputs. -/

namespace Manin

open NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (q : ∀ i, (Ideal (𝓞 (K i)))⁰)

/-- The finite parent union is a disjoint partition of its tuples. -/
theorem unitary_mix_parent_sum (N : ℕ) (c : UnitaryLabels q) (t : ι → ℝ)
    (f : UnitaryTuple q → ℂ) :
    (∑ J ∈ (unitaryMixOffsets ι N).biUnion (unitaryMixParent q c t), f J) =
      ∑ d ∈ unitaryMixOffsets ι N, ∑ J ∈ unitaryMixParent q c t d, f J := by
  classical
  exact Finset.sum_biUnion (unitary_actual_mix_disjoint q c t N)

/-- A compact height window and a bounded truncated shift put all nonzero
terms into the same finite family of half-open dyadic parents. The finite
set `S` contains the truncated coefficient's support; it need not contain
whole parents. This is a finite-support input, not an assumed sum equality. -/
theorem unitary_mix_reindex_of_window {R U : ℝ} (hR : 0 ≤ R) (hU : 0 ≤ U) :
    ∃ N : ℕ, ∀ (c : UnitaryLabels q) (t u : ι → ℝ)
      (S : Finset (UnitaryTuple q)) (ψ : (ι → ℝ) → ℂ)
      (g : UnitaryTuple q → ℂ) (C : ℝ),
      ‖u‖ ≤ U →
      (∀ J ∈ S, ∀ i, narrowClass (J i) = c i) →
      (∀ J ∈ S, unitaryFree q J) →
      (∀ J ∈ S, ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) ≠ 0 →
        ‖u - t + fun i ↦ Real.log (idealNorm (J i))‖ ≤ R) →
      (∀ J, J ∉ S → g J = 0) →
      (∑ J ∈ S, ((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
        ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) * g J) =
      ∑ d ∈ unitaryMixOffsets ι N, ∑ J ∈ unitaryMixParent q c t d,
        ((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
          ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) * g J := by
  classical
  obtain ⟨N, hcover⟩ := unitary_actual_mix_cover q hR hU
  refine ⟨N, ?_⟩
  intro c t u S ψ g C hu hc hf hsupp hg
  let P : Finset (UnitaryTuple q) :=
    (unitaryMixOffsets ι N).biUnion (unitaryMixParent q c t)
  let F : UnitaryTuple q → ℂ := fun J ↦
    ((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
      ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) * g J
  let T := S ∪ P
  have hzeroS : ∀ J ∈ T, J ∉ S → F J = 0 := by
    intro J _ hJS
    simp [F, hg J hJS]
  have hzeroP : ∀ J ∈ T, J ∉ P → F J = 0 := by
    intro J hJT hJP
    have hJ : J ∈ S := by
      rcases Finset.mem_union.mp hJT with hJS | hJPinP
      · exact hJS
      · exact (hJP hJPinP).elim
    have hψ : ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) = 0 := by
      by_contra hn
      obtain ⟨d, hd, hJd⟩ := (hcover c t u hu).2 J (hc J hJ) (hf J hJ)
        (hsupp J hJ hn)
      exact hJP (Finset.mem_biUnion.mpr ⟨d, hd, hJd⟩)
    simp [F, hψ]
  change (∑ J ∈ S, F J) = ∑ d ∈ unitaryMixOffsets ι N,
    ∑ J ∈ unitaryMixParent q c t d, F J
  calc
    (∑ J ∈ S, F J) = ∑ J ∈ T, F J :=
      Finset.sum_subset Finset.subset_union_left hzeroS
    _ = ∑ J ∈ P, F J :=
      (Finset.sum_subset Finset.subset_union_right hzeroP).symm
    _ = _ := unitary_mix_parent_sum q N c t F

end Manin
