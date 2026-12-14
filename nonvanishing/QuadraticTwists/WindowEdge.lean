import QuadraticTwists.DetectorWindow
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # The lower endpoint of a prime window in (14.2) -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Filter Topology Finset Real

/-- The local product weight has absolute value at most the reciprocal
of the index, including at primes dividing either conductor. -/
theorem edge_weight (D E : Twist) (p : ℕ) : |wt D E p| ≤ 1 / (p:ℝ) := by
  have h (T : Twist) : |(T.value p).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (T.χ.norm_le_one _)
  rw [wt,alpha,alpha,div_mul_div_comm,Real.mul_self_sqrt (Nat.cast_nonneg _),
    abs_div,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ p from Nat.cast_nonneg p)]
  exact div_le_div_of_nonneg_right (mul_le_one₀ (h D) (abs_nonneg _) (h E))
    (Nat.cast_nonneg _)

/-- There can be at most one integer at the left endpoint. -/
theorem window_edge_bound (D E : Twist) {a b X : ℝ} (hX : 1 < X) (k : ℕ) :
    |wm X D E (window X a b true) k - wm X D E (window X a b false) k| ≤
      |a|^k / X^a := by
  have hsub : window X a b false ⊆ window X a b true := by
    intro p hp
    simp only [window,mem_filter,Bool.false_eq_true,if_false,if_true] at hp ⊢
    exact ⟨hp.1,hp.2.1.le,hp.2.2⟩
  have hx := zero_lt_one.trans hX
  let A := window X a b true \ window X a b false
  have hedge (p : ℕ) (hp : p ∈ A) : time X p = a ∧ (p:ℝ) = X^a := by
    obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
    simp only [window,mem_filter,Bool.false_eq_true,if_false,if_true] at hp ho
    have he : time X p = a :=
      le_antisymm (le_of_not_gt fun h => ho ⟨hp.1,h,hp.2.2⟩) hp.2.1
    have hpos : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp.1).2.pos
    refine ⟨he,Real.log_injOn_pos (Set.mem_Ioi.mpr hpos)
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hx a)) ?_⟩
    rw [Real.log_rpow hx]
    exact (div_eq_iff (Real.log_pos hX).ne').mp he
  rw [wm,wm,← sum_sdiff_eq_sub hsub]
  change |∑ p ∈ A, wt D E p * time X p ^ k| ≤ _
  rcases A.eq_empty_or_nonempty with he|⟨p,hp⟩
  · rw [he,sum_empty,abs_zero]
    positivity
  obtain ⟨ht,he⟩ := hedge p hp
  rw [sum_eq_single_of_mem p hp]
  · rw [abs_mul,ht,abs_pow,← he]
    exact (mul_le_mul_of_nonneg_right (edge_weight D E p) (by positivity : 0 ≤ |a|^k)).trans_eq
      (by ring)
  intro q hq hne
  exact (hne (Nat.cast_injective (R := ℝ) ((hedge q hq).2.trans he.symm))).elim

theorem window_edge (D E : Twist) {a b : ℝ} (ha : 0 < a) (_hab : a < b) (k : ℕ) :
    Tendsto (fun X : ℝ => wm X D E (window X a b true) k -
      wm X D E (window X a b false) k) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := |a|^k)).div_atTop (tendsto_rpow_atTop ha))
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  rw [Real.norm_eq_abs]
  exact window_edge_bound D E hX k

end QuadraticTwists.Arithmetic.Joint
