import HilbertSatakeRecurrence

/-! §23. The unramified recurrence determines the Satake sum.
The tempered bound uses each summand separately and also covers
coincident parameters. -/
namespace QuadraticTwists.Hilbert.Hecke
open Finset
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c)

theorem mixed_unram_value (hc : c = 0) (hq : 1 < T.q) (α β : ℂ)
    (hm : α * β = 1) (hb : T.b = (α+β) * (Real.sqrt T.q:ℂ)⁻¹) (n : ℕ) :
    T.a n = satakeValue T.q α β n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T.zero,satakeValue,satakeSum]
  | one =>
    rw [Nat.cast_one,T.unram hc 1 (by decide),sub_self,T.zero,T.neg (1-2) (by decide),
      mul_one,mul_zero,sub_zero,hb,satake_one]
  | more n h0 h1 =>
    rw [T.unram hc _ (by omega),show ((n+2:ℕ):ℤ)-1 = ↑(n+1:ℕ) by omega,
      show ((n+2:ℕ):ℤ)-2 = ↑n by omega,h0,h1,
      satake_scaled (zero_le_one.trans hq.le) α β hm n,satake_one,hb]

theorem mixed_unram_bound (hc : c = 0) (hq : 1 < T.q) (α β : ℂ)
    (ha : ‖α‖ = 1) (hm : α * β = 1) (hb : T.b = (α+β) * (Real.sqrt T.q:ℂ)⁻¹) (n : ℕ) :
    ‖T.a n‖ ≤ ((n:ℝ)+1) * (Real.sqrt T.q)⁻¹ ^ n := by
  have hβ : ‖β‖ = 1 := by simpa [norm_mul,ha] using congrArg norm hm
  have hs : ‖satakeSum α β n‖ ≤ (n:ℝ)+1 := by
    unfold satakeSum
    refine (norm_sum_le _ _).trans ?_
    simp [norm_mul,norm_pow,ha,hβ]
  rw [mixed_unram_value T hc hq α β hm hb,satakeValue,norm_mul,norm_pow,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

end QuadraticTwists.Hilbert.Hecke
