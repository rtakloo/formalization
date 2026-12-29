import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-! §27 lines 6306–6312. Interpolate the active factors linearly
between one and their maximum. No individual coordinate length is
rounded or assumed to exceed one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real
open scoped Classical
variable {ι : Type} [Fintype ι]

theorem tt_length_reduce (A : Finset ι) (q : ι → ℝ) (L : ℝ)
    (hl : 1 ≤ L) (hu : L ≤ ∏ v ∈ A, max 1 (q v)) :
    ∃ s : ι → ℝ, (∀ v, 0 < s v ∧ s v ≤ 1) ∧ (∀ v ∉ A, s v = 1) ∧
      (∀ v ∈ A, q v ≤ 1 → s v = 1) ∧ (∀ v ∈ A, 1 ≤ q v → 1 ≤ q v*s v) ∧
      (∏ v ∈ A, max 1 (q v*s v)) = L ∧ (∏ v, s v) = L/(∏ v ∈ A, max 1 (q v)) := by
  let M := fun v => max 1 (q v)
  let g := fun (t : ℝ) (v : ι) => 1+t*(M v-1)
  let f := fun t => ∏ v ∈ A, g t v
  have h0 : f 0 = 1 := by simp [f,g]
  have h1 : f 1 = ∏ v ∈ A, max 1 (q v) := by simp [f,g,M]
  have hf : Continuous f := by
    unfold f g
    exact continuous_finset_prod _ fun _ _ => by fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hf.continuousOn
    (show L ∈ Set.Icc (f 0) (f 1) by rw [h0,h1]; exact ⟨hl,hu⟩)
  have hm (v) : 1 ≤ M v := le_max_left _ _
  have hp (v) : 0 < M v := zero_lt_one.trans_le (hm v)
  have hg (v) : 1 ≤ g t v ∧ g t v ≤ M v := by
    unfold g
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr (hm v))),
      by linarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr (hm v))]⟩
  let s := fun v => if v ∈ A then g t v/M v else 1
  have hi (v) (hv : v ∉ A) : s v = 1 := if_neg hv
  have hs (v) (hv : v ∈ A) : M v*s v = g t v := by
    rw [show s v = g t v/M v from if_pos hv,mul_div_cancel₀ _ (hp v).ne']
  have hs0 (v) (hv : v ∈ A) (h : q v ≤ 1) : s v = 1 := by
    have hM : M v = 1 := max_eq_left h
    simpa [g,hM] using hs v hv
  have hs1 (v) (hv : v ∈ A) (h : 1 ≤ q v) : 1 ≤ q v*s v := by
    have hM : M v = q v := max_eq_right h
    simpa only [← hs v hv,hM] using (hg v).1
  refine ⟨s,?_,hi,hs0,hs1,?_,?_⟩
  · intro v
    by_cases hv : v ∈ A
    · rw [show s v = g t v/M v from if_pos hv]
      exact ⟨div_pos (zero_lt_one.trans_le (hg v).1) (hp v),(div_le_one (hp v)).mpr (hg v).2⟩
    rw [hi v hv]
    exact ⟨zero_lt_one,le_rfl⟩
  · refine (prod_congr rfl ?_).trans he
    intro v hv
    rcases le_total (q v) 1 with h|h
    · rw [hs0 v hv h,mul_one]
      simp [g,M,max_eq_left h]
    · rw [max_eq_right (hs1 v hv h),← hs v hv,show M v = q v from max_eq_right h]
  · rw [← prod_subset (subset_univ A) (f:=s) (fun v _ hv => hi v hv)]
    apply (eq_div_iff (zero_lt_one.trans_le (hl.trans hu)).ne').mpr
    rw [mul_comm,← prod_mul_distrib]
    exact (prod_congr rfl hs).trans he

theorem tt_length_reduce_target (A : Finset ι) (κ : ι → ℝ) (c X K : ℝ)
    (hx : 1 ≤ X) (hk : (∏ v ∈ A, max 1 (c^2*κ v)) ≤ K) :
    let M := ∏ v ∈ A, max 1 (c^2*κ v)
    ∃ s : ι → ℝ, (∀ v, 0 < s v ∧ s v ≤ 1) ∧ (∀ v ∉ A, s v = 1) ∧
      (∀ v ∈ A, c^2*κ v ≤ 1 → s v = 1) ∧
      (∀ v ∈ A, 1 ≤ c^2*κ v → 1 ≤ c^2*κ v*s v) ∧
      (∏ v ∈ A, max 1 (c^2*κ v*s v)) = min M X ∧
      (∏ v, s v) = min 1 (X/M) ∧ min 1 (X/K) ≤ ∏ v, s v := by
  intro M
  have hm : 1 ≤ M := by
    simpa only [prod_const_one] using prod_le_prod (s:=A) (f:=fun _ => (1:ℝ))
      (g:=fun v => max 1 (c^2*κ v)) (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)
  have hp := zero_lt_one.trans_le hm
  obtain ⟨s,hs,hi,h0,h1,hl,he⟩ := tt_length_reduce A (fun v => c^2*κ v) (min M X)
    (le_min hm hx) (min_le_left _ _)
  have hv : (∏ v, s v) = min 1 (X/M) := by
    refine he.trans ?_
    change min M X / M = _
    rcases le_total M X with h|h
    · rw [min_eq_left h,div_self hp.ne',min_eq_left ((one_le_div hp).mpr h)]
    · rw [min_eq_right h,min_eq_right ((div_le_one hp).mpr h)]
  refine ⟨s,hs,hi,h0,h1,hl,hv,?_⟩
  rw [hv]
  exact min_le_min le_rfl (div_le_div_of_nonneg_left (zero_le_one.trans hx) hp hk)

end QuadraticTwists.Hilbert.Hecke
