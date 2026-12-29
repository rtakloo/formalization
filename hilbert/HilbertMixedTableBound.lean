import HilbertMixedUnramBound
import Mathlib.Analysis.SpecificLimits.Normed

/-! §23. One summable bound for the newvector table at all
conductors, uniform in the tempered parameters. -/
namespace QuadraticTwists.Hilbert.Hecke

theorem mixed_table_bound {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {h : X} {c : ℕ} (T : NewvectorTable X h c) (hq : 1 < T.q)
    (unram : c = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      T.b = (α+β) * (Real.sqrt T.q:ℂ)⁻¹)
    (special : c = 1 → T.b^2 = ((T.q:ℂ)⁻¹)^2) (n : ℕ) :
    ‖T.a n‖ ≤ ((n:ℝ)+1) * (Real.sqrt T.q)⁻¹ ^ n := by
  by_cases h0 : c = 0
  · obtain ⟨α,β,ha,hm,hb⟩ := unram h0
    exact mixed_unram_bound T h0 hq α β ha hm hb n
  have hp := zero_lt_one.trans hq
  by_cases h1 : c = 1
  · have hb : ‖T.b‖ = T.q⁻¹ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (inv_pos.mpr hp).le).mp
      simpa only [norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le] using
        congrArg norm (special h1)
    have hv (j : ℕ) : T.a j = T.b^j := by
      induction j with
      | zero => simp [T.zero]
      | succ j ih =>
        rw [T.special h1 _ (by omega),Nat.cast_succ,add_sub_cancel_right,ih,pow_succ']
    have hs : Real.sqrt T.q ≤ T.q := by nlinarith [Real.sq_sqrt hp.le]
    have hi : T.q⁻¹ ≤ (Real.sqrt T.q)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) hs
    rw [hv,norm_pow,hb]
    exact (pow_le_pow_left₀ (inv_pos.mpr hp).le
      hi n).trans
      (le_mul_of_one_le_left (by positivity) (by simp))
  cases n with
  | zero => simp [T.zero]
  | succ n =>
    rw [T.deep (by omega) _ (by omega),norm_zero]
    positivity

theorem mixed_decay_summable {q : ℝ} (hq : 1 < q) :
    Summable fun n : ℕ => ((n:ℝ)+1) * (Real.sqrt q)⁻¹ ^ n := by
  have hp := zero_lt_one.trans hq
  have hs : 1 < Real.sqrt q := by nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg q]
  have hr : ‖(Real.sqrt q)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hs
  simpa only [pow_one,add_mul,one_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add (summable_geometric_of_norm_lt_one hr)

end QuadraticTwists.Hilbert.Hecke
