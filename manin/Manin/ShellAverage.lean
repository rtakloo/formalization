import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Lemma 6.3. Aggregate the estimates on disjoint good cells of a
normalized tube and retain the exceptional probability separately. -/

namespace Manin
open MeasureTheory Set

variable {D I : Type*} [MeasurableSpace D] {μ : Measure D} [IsProbabilityMeasure μ]
    {J : Finset I} {T : I → Set D} {δ c : ℝ}

theorem shell_integral_bound (hd : Set.PairwiseDisjoint (↑J) T)
    (hm : ∀ i ∈ J, MeasurableSet (T i))
    (hb : μ.real (⋃ i ∈ J, T i)ᶜ ≤ δ) (hc : 0 ≤ c)
    {F : D → ℂ} (hi : Integrable F μ) (h1 : ∀ x, ‖F x‖ ≤ 1)
    (he : ∀ i ∈ J, ‖∫ x in T i, F x ∂μ‖ ≤ c * μ.real (T i)) :
    ‖∫ x, F x ∂μ‖ ≤ c + δ := by
  have hU : MeasurableSet (⋃ i ∈ J, T i) := Finset.measurableSet_biUnion _ hm
  rw [← integral_add_compl hU hi, integral_finset_biUnion J hm hd (fun _ _ => hi.integrableOn)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum he).trans
    rw [← Finset.mul_sum, ← measureReal_biUnion_finset hd hm]
    exact mul_le_of_le_one_right hc measureReal_le_one
  · exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) (fun x _ => h1 x)).trans
      (by rwa [one_mul])

theorem shell_prob_bound (hd : Set.PairwiseDisjoint (↑J) T)
    (hm : ∀ i ∈ J, MeasurableSet (T i))
    (hb : μ.real (⋃ i ∈ J, T i)ᶜ ≤ δ) (hc : 0 ≤ c)
    {S : Set D} (he : ∀ i ∈ J, μ.real (S ∩ T i) ≤ c * μ.real (T i)) :
    μ.real S ≤ c + δ := by
  let U := ⋃ i ∈ J, T i
  have hsub : S ⊆ (⋃ i ∈ J, S ∩ T i) ∪ Uᶜ := by
    intro x hx
    by_cases h : x ∈ U
    · obtain ⟨i,hi,ht⟩ := Set.mem_iUnion₂.mp h
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨i,hi,hx,ht⟩)
    · exact Or.inr h
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ hb))
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum he).trans
  rw [← Finset.mul_sum, ← measureReal_biUnion_finset hd hm]
  exact mul_le_of_le_one_right hc measureReal_le_one

theorem shell_common_rate {p C b : ℝ} (hp : 2 ≤ p) (hb : 0 ≤ b) :
    b / (p-1) + C / p ≤ (C+2*b)/p ∧ (2*(C+2*b) ≤ p → (C+2*b)/p ≤ 1/2) := by
  have hp' : 0 < p := by linarith
  constructor
  · rw [add_div,add_comm (C/p)]
    have ht : b / (p-1) ≤ 2*b/p :=
      (div_le_div_iff₀ (by linarith : 0 < p-1) hp').mpr (by nlinarith)
    exact add_le_add ht le_rfl
  · intro h
    exact (div_le_iff₀ hp').mpr (by linarith)

end Manin
