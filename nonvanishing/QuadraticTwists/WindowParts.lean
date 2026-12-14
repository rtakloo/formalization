import QuadraticTwists.WindowScale

/-! # Partial summation on a logarithmic prime window in §14

The cumulative function includes the jump at its upper endpoint.
Consequently the window is open on the left and closed on the right.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Finset Real Filter Topology MeasureTheory

theorem jump_integrable (a b u c : ℝ) :
    IntervalIntegrable (fun t => if u ≤ t then c else 0) volume a b := by
  have hm : Monotone (fun t => if u ≤ t then (1:ℝ) else 0) := by
    intro x y h
    dsimp only
    split_ifs <;> linarith
  simpa only [mul_ite,mul_one,mul_zero] using
    (hm.intervalIntegrable (μ := volume) (a := a) (b := b)).const_mul c

theorem scaled_integrable (D E : Twist) {X a b : ℝ} (hx : 1 < X)
    (hab : a < b) (hb : b ≤ 2) : IntervalIntegrable (scaled X D E) volume a b := by
  let A (p : ℕ) (t : ℝ) := if time X p ≤ t then wt D E p * time X p else 0
  have hi : IntervalIntegrable (∑ p ∈ primes (X^2), A p) volume a b :=
    IntervalIntegrable.sum _ fun _ _ => jump_integrable _ _ _ _
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Set.uIoc_of_le hab.le] at ht
  rw [scaled_eq D E hx (ht.2.trans hb),sum_apply]

theorem jump_parts {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (Set.Icc a b))
    (u c : ℝ) :
    (if a < u ∧ u ≤ b then c*f u else 0) =
      f b * (if u ≤ b then c else 0) - f a * (if u ≤ a then c else 0) -
      ∫ t in a..b, g t * (if u ≤ t then c else 0) := by
  have hright (v : ℝ) (hv : v ∈ Set.Icc a b) (hu : u ≤ v) :
      (∫ t in v..b, g t * (if u ≤ t then c else 0)) = (f b - f v)*c := by
    have he : Set.uIcc v b ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le hv.2]
      exact Set.Icc_subset_Icc hv.1 le_rfl
    have hi := (hg.intervalIntegrable_of_Icc (μ := volume) hab.le).mono_set
      (show Set.uIcc v b ⊆ Set.uIcc a b by rw [Set.uIcc_of_le hab.le]; exact he)
    have ht : (∫ t in v..b, g t * (if u ≤ t then c else 0)) =
        ∫ t in v..b, g t*c := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hv.2] at ht
      rw [if_pos (hu.trans ht.1)]
    rw [ht,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t h => hf t (he h)) hi]
  by_cases h₀ : u ≤ a
  · rw [if_neg (fun h => (not_lt.mpr h₀) h.1),if_pos (h₀.trans hab.le),if_pos h₀,
      hright a ⟨le_rfl,hab.le⟩ h₀]
    ring
  by_cases h₁ : u ≤ b
  · have hu := lt_of_not_ge h₀
    have hi := (jump_integrable a b u c).continuousOn_mul
      (show ContinuousOn g (Set.uIcc a b) by rw [Set.uIcc_of_le hab.le]; exact hg)
    have hl : (∫ t in a..u, g t * (if u ≤ t then c else 0)) = 0 := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ u := by simp [ae_iff]
      apply intervalIntegral.integral_zero_ae
      filter_upwards [hne] with t ht
      rw [Set.uIoc_of_le hu.le]
      intro h
      rw [if_neg (fun h' => ht (le_antisymm h.2 h')),mul_zero]
    have hL : Set.uIcc a u ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hu.le,Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc le_rfl h₁
    have hR : Set.uIcc u b ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le h₁,Set.uIcc_of_le hab.le]
      exact Set.Icc_subset_Icc hu.le le_rfl
    rw [if_pos ⟨hu,h₁⟩,if_pos h₁,if_neg h₀,
      ← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set hL) (hi.mono_set hR),
      hl,hright u ⟨hu.le,h₁⟩ le_rfl]
    ring
  · have hz : (∫ t in a..b, g t * (if u ≤ t then c else 0)) = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hab.le] at ht
      rw [if_neg (fun h => h₁ (h.trans ht.2)),mul_zero]
    rw [if_neg (fun h => h₁ h.2),if_neg h₁,if_neg h₀,hz]
    ring

/-- Exact partial summation, including jumps at a and b. -/
theorem window_parts (D E : Twist) {X a b : ℝ} (hx : 1 < X)
    (hab : a < b) (hb : b ≤ 2) {f g : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (Set.Icc a b)) :
    (∑ p ∈ window X a b false, wt D E p * time X p * f (time X p)) =
      f b * scaled X D E b - f a * scaled X D E a -
        ∫ t in a..b, g t * scaled X D E t := by
  let A (p : ℕ) (t : ℝ) := g t * (if time X p ≤ t then wt D E p * time X p else 0)
  have hi (p : ℕ) (_ : p ∈ primes (X^2)) : IntervalIntegrable (A p) volume a b :=
    (jump_integrable a b (time X p) (wt D E p * time X p)).continuousOn_mul
      (by rw [Set.uIcc_of_le hab.le]; exact hg)
  have he : (∫ t in a..b, g t * scaled X D E t) =
      ∑ p ∈ primes (X^2), ∫ t in a..b, A p t := by
    rw [← intervalIntegral.integral_finset_sum hi]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab.le] at ht
    rw [scaled_eq D E hx (ht.2.trans hb),mul_sum]
  rw [he,scaled_eq D E hx hb,scaled_eq D E hx (hab.le.trans hb),
    mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,window,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simpa only [A,Bool.false_eq_true,if_false] using
    jump_parts hab hf hg (time X p) (wt D E p * time X p)

end QuadraticTwists.Arithmetic.Joint
