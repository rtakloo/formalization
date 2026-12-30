import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic

/-! Lemma 3.3, Step 1. A counting asymptotic implies a bound on the
total variation of every translated log interval of fixed length. -/

namespace Manin

open Filter Topology

variable {P : Type*} {N : P → ℝ} {W : ℝ → Finset P} {c : ℝ} {χ : P → ℂ}

/-- Below one the window is empty. Between one and the asymptotic
range, a single finite window gives a uniform bound. -/
theorem ideal_count_bound (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hcnt : Tendsto (fun X : ℝ => ((W X).card : ℝ) / X) atTop (𝓝 c)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, 0 < X → ((W X).card : ℝ) ≤ M * X := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hcnt.eventually (gt_mem_nhds (lt_add_one c)))
  let M := max (c + 1) ((W R).card : ℝ)
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (le_max_right _ _)
  refine ⟨M, hM, fun X hX => ?_⟩
  by_cases h : R ≤ X
  · exact (div_le_iff₀ hX).mp ((le_of_lt (hR X h)).trans (le_max_left _ _))
  by_cases hx : 1 ≤ X
  · have hs : W X ⊆ W R := fun i hi =>
      (hW R i).mpr (((hW X i).mp hi).trans (le_of_not_ge h))
    calc
      _ ≤ ((W R).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hs)
      _ ≤ M := le_max_right _ _
      _ ≤ M * X := le_mul_of_one_le_right hM hx
  · have he : W X = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr fun i hi =>
      hx ((hN i).trans ((hW X i).mp hi))
    rw [he, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hM hX.le

/-- The bound is uniform in the translate t, including negative translates. -/
theorem ideal_variation_bound [DecidableEq P] (hN : ∀ i, 1 ≤ N i)
    (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hcnt : Tendsto (fun X : ℝ => ((W X).card : ℝ) / X) atTop (𝓝 c))
    (hχ : ∀ i, ‖χ i‖ ≤ 1) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ∑ i ∈ W (Real.exp (t+b)) \ W (Real.exp (t+a)), ‖χ i / (N i : ℂ)‖ ≤ M := by
  obtain ⟨C, hC, hc⟩ := ideal_count_bound hN hW hcnt
  refine ⟨C * Real.exp (b-a), mul_nonneg hC (Real.exp_pos _).le, fun t => ?_⟩
  let S := W (Real.exp (t+b)) \ W (Real.exp (t+a))
  have hsub : S ⊆ W (Real.exp (t+b)) := Finset.sdiff_subset
  calc
    _ ≤ ∑ _i ∈ S, 1 / Real.exp (t+a) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : Real.exp (t+a) < N i :=
        lt_of_not_ge (mt (hW _ i).mpr (Finset.mem_sdiff.mp hi).2)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le (hN i))]
      exact div_le_div₀ zero_le_one (hχ i) (Real.exp_pos _) hi'.le
    _ = (S.card : ℝ) / Real.exp (t+a) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ C * Real.exp (t+b) / Real.exp (t+a) :=
      div_le_div_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hc _ (Real.exp_pos _)))
        (Real.exp_pos _).le
    _ = C * Real.exp (b-a) := by
      rw [mul_div_assoc, ← Real.exp_sub, add_sub_add_left_eq_sub]

end Manin
