import Manin.BigDiscard

/-! Section 10, criticalmeasure and badbase. The error estimate for
the whole group and the bound for the projection outside integral
base points come from the same discarded cells. -/

namespace Manin
open MeasureTheory Set IsDedekindDomain Filter Asymptotics
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (ℓ κ : J → ℝ)
    (F : J → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] [∀ j, Algebra K (F j)]
    (hcov : ∀ w, w ∉ S ↔ ∃ n, V n = w)
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} [∀ v, IsFiniteMeasure (μ v)]
    {u : ∀ v, X v → J → ℝ} (C : ∀ v, ContactCell F hcov v → Set (X v))

theorem big_critical_mass (hℓ : ∀ j, 0 < ℓ j)
    (hu : ∀ v x, 0 ≤ u v x) (hmeas : ∀ v, Measurable (u v))
    (hc : ∀ v i, MeasurableSet (C v i))
    (hd : ∀ v, Pairwise (fun i j => Disjoint (C v i) (C v j)))
    (hw : ∀ v i, ∀ x ∈ C v i, u v x = cellShift F hcov v i)
    (hempty : ∀ v j P, (fieldRow (F j) hcov).degree v P ≠ 1 → C v (some ⟨j,P⟩) = ∅)
    (href : ∀ v, (μ v).real (C v none) = 1)
    (ha : (fun v => (μ v).real (⋃ i, C v i)ᶜ) =O[atTop] (fun v => (placeNorm V v)⁻¹ ^ 2))
    {n : ℕ} (hdim : ∀ _ : J, 1 ≤ n)
    (hb : BranchSums F hcov (fun _ => .trivial) C μ (fun _ _ => 1) (fun _ => 1) n)
    {E : ∀ v, Set (X v)}
    (hgood : ∀ v k, C v (bigRetain ℓ κ F hcov v k) ⊆ E v) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
      (fun v => (bigWeighted ℓ κ (μ v) (u v)).real (E v)ᶜ) =O[atTop]
        (fun v => placeNorm V v ^ (-(1+ε))) ∧
      LocalEstimate (placeNorm V) ε (fun j : ↥(bigCritical ℓ κ) => fieldRow (F j.val) hcov)
        (fun v => bigWeighted ℓ κ (μ v) (u v))
        (fun v x => bigHeightProjection ℓ κ (u v x)) (fun _ _ => 1) := by
  obtain ⟨D,hD,he⟩ := big_cell_errors F hcov C hempty href hdim hb
  have hm := big_cell_mass_bound F hcov C hD he
  obtain ⟨ε,hε,hε',ha'⟩ := big_discard_bound ℓ κ F hcov C hℓ hu hc hw ha
    (add_nonneg hD zero_le_one) hm
  haveI hfin : ∀ v, IsFiniteMeasure (bigWeighted ℓ κ (μ v) (u v)) :=
    fun v => big_weighted_finite ℓ κ (μ v) (u v) hℓ (hu v)
  refine ⟨ε,hε,hε',IsBigO.trans (isBigO_of_le atTop fun v => ?_) ha',?_⟩
  · rw [Real.norm_of_nonneg measureReal_nonneg,Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (compl_subset_compl.mpr (iUnion_subset (hgood v)))
  · refine localEstimate_of_cells_eps (bigFields ℓ κ F) hcov (fun _ => .trivial)
      (fun v k => C v (bigRetain ℓ κ F hcov v k))
      (fun v => (bigHeightProjection ℓ κ).continuous.measurable.comp (hmeas v))
      (fun _ => integrable_const _) (fun _ _ => (norm_one (α := ℂ)).le)
      (fun v _ => hc v _) (fun v _ _ h => hd v ((big_retain_injective ℓ κ F hcov v).ne h))
      ?_ hε' ha' hD ?_
    · intro v i x hx
      rw [Function.comp_apply,hw v _ x hx]
      exact (big_retain_contact ℓ κ F hcov v i).1
    · filter_upwards [he] with v hev i
      have ht := hev (bigRetain ℓ κ F hcov v i)
      rw [setIntegral_const] at ht
      rw [setIntegral_const,big_retain_weight ℓ κ F hcov v (C v) (μ v) (hc v) (hw v),
        big_retain_mass]
      exact ht

end Manin
