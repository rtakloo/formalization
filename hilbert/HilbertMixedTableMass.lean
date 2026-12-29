import HilbertMixedTableBound

/-! §23. Sum the tempered bounds on all integral shells and bound
both coefficients of the shell expansion uniformly. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke

def mixedDecayMass (q : ℝ) := ∑' n : ℕ, ((n:ℝ)+1)*(Real.sqrt q)⁻¹ ^ n

theorem mixed_table_mass {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {h : X} {c : ℕ} (T : NewvectorTable X h c) (hq : 1 < T.q)
    (unram : c = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ α*β = 1 ∧
      T.b = (α+β) * (Real.sqrt T.q:ℂ)⁻¹)
    (special : c = 1 → T.b^2 = ((T.q:ℂ)⁻¹)^2) :
    (Summable fun k : ℤ => ‖T.a k‖) ∧ (∑' k : ℤ, ‖T.a k‖) ≤ mixedDecayMass T.q ∧
      ‖oldFirst T‖ ≤ 2 ∧ ‖oldSecond T‖ ≤ 1 := by
  have hd := mixed_decay_summable hq
  have hb := mixed_table_bound T hq unram special
  have hs : Summable fun n : ℕ => ‖T.a n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hd
  have hi : Function.Injective (fun n : ℕ => (n:ℤ)) := Nat.cast_injective
  have hz : HasSum (fun k : ℤ => ‖T.a k‖) (∑' n : ℕ, ‖T.a n‖) := by
    refine (hi.hasSum_iff (f := fun k => ‖T.a k‖) ?_).mp hs.hasSum
    intro k hk
    have hn : k < 0 := lt_of_not_ge fun h => hk ⟨k.toNat,Int.toNat_of_nonneg h⟩
    simp only [T.neg k hn,norm_zero]
  have hp := zero_lt_one.trans hq
  refine ⟨hz.summable,hz.tsum_eq.trans_le (hs.tsum_le_tsum hb hd),?_,?_⟩
  · have h1 := old_recurrence T 1
    rw [sub_self,T.zero,T.neg (1-2) (by decide),mul_one,mul_zero,add_zero,
      if_neg (by decide),sub_eq_zero] at h1
    have h2 := hb 1
    rw [Nat.cast_one,Nat.cast_one,pow_one,one_add_one_eq_two,h1] at h2
    have hr : 1 < Real.sqrt T.q := by nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg T.q]
    exact h2.trans (mul_le_of_le_one_right (by norm_num) (inv_lt_one_of_one_lt₀ hr).le)
  unfold oldSecond
  split
  · rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact (inv_lt_one_of_one_lt₀ hq).le
  simp

end QuadraticTwists.Hilbert.Hecke
