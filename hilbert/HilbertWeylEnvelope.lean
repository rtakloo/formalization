import HilbertSatakeRecurrence

/-! §23. An absolute summable envelope for the normalized newvector
table, uniform over conductor and the tempered Satake circle. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset

def newEnvelope (q : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then (n.toNat+1:ℝ) * (Real.sqrt q)⁻¹ ^ n.toNat else 0

theorem envelope_summable {q : ℝ} (hq : 1 < q) : Summable (newEnvelope q) := by
  have hp : 0 < q := zero_lt_one.trans hq
  have hs : 1 < Real.sqrt q := by
    rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _),one_pow,Real.sq_sqrt hp.le]
    exact hq
  have he := inv_lt_one_of_one_lt₀ hs
  have hr := (inv_pos.mpr (Real.sqrt_pos.mpr hp)).le
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · have ht := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs,abs_of_nonneg hr] : ‖(Real.sqrt q)⁻¹‖ < 1)
    simpa [newEnvelope,add_mul] using ht.add (summable_geometric_of_lt_one hr he)
  rw [← summable_nat_add_iff 1]
  convert (summable_zero : Summable (fun _ : ℕ => (0:ℝ))) using 1

theorem satake_envelope {q : ℝ} (α β : ℂ) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1) (n : ℕ) :
    ‖satakeValue q α β n‖ ≤ newEnvelope q n := by
  have he : ‖satakeSum α β n‖ ≤ (n:ℝ)+1 := by
    unfold satakeSum
    exact (norm_sum_le _ _).trans (by simp [norm_mul,norm_pow,ha,hb])
  simp only [satakeValue,norm_mul,norm_pow,norm_inv,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    newEnvelope,Int.natCast_nonneg,if_true,Int.toNat_natCast]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c)

structure TemperedTable : Prop where
  residue : 1 < T.q
  circle : c = 0 → ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧
    ∀ n : ℕ, T.a n = satakeValue T.q α β n
  special : c = 1 → T.b^2 = ((T.q:ℂ)⁻¹)^2

/-- For the table obtained from Schmidt's values, the only additional
input is the tempered unramified Satake parameter at the first shell.
We recover the second norm and every higher shell by recurrence. -/
theorem tempered_of_schmidt (V : SchmidtValues T.q c T.a)
    (ht : c = 0 → ∃ α β : ℂ, α*β = 1 ∧ ‖α‖ = 1 ∧
      T.a 1 = (α+β) * (Real.sqrt T.q:ℂ)⁻¹) : TemperedTable T := by
  refine ⟨V.residue,?_,?_⟩
  · intro hc
    obtain ⟨α,β,hm,ha,h1⟩ := ht hc
    have hb : ‖β‖ = 1 := by
      have e := congrArg norm hm
      rwa [norm_mul,ha,one_mul,norm_one] at e
    refine ⟨α,β,ha,hb,?_⟩
    have hfirst : T.a 1 = satakeValue T.q α β 1 := h1.trans (satake_one _ _ _).symm
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [schmidt_zero V,satakeValue,satakeSum]
    | one => exact hfirst
    | more n ih0 ih1 =>
      rw [schmidt_unram V hc _ (by omega),
        show ((n+2:ℕ):ℤ)-1 = ((n+1:ℕ):ℤ) by omega,
        show ((n+2:ℕ):ℤ)-2 = (n:ℤ) by omega,
        ih0,ih1,hfirst,satake_scaled (zero_le_one.trans V.residue.le) α β hm n]
  intro hc
  have he := T.special hc 1 zero_lt_one
  rw [sub_self,T.zero,mul_one] at he
  rw [← he]
  exact schmidt_special_square V hc

/-- The direct construction combines the smooth model, valuation
values and first Satake parameter, without a recurrence premise. -/
theorem tempered_from_values {q : ℝ} {a : ℤ → ℂ} (V : SchmidtValues q c a)
    {S : Type} [AddCommGroup S] [Module ℂ S] (embed : S →ₗ[ℂ] X)
    (embedding : Function.Injective embed)
    {ι : Type} [Nonempty ι] (kir : S →ₗ[ℂ] (ℤ → ι → ℂ)) (inj : Function.Injective kir)
    (v : S) (hv : embed v = h) (shell : ∀ n i, kir v n i = if n = 0 then 1 else 0)
    (W : ℕ → S) (values : ∀ j n i, kir (W j) n i = a (n-j))
    (ht : c = 0 → ∃ α β : ℂ, α*β = 1 ∧ ‖α‖ = 1 ∧
      a 1 = (α+β) * (Real.sqrt q:ℂ)⁻¹) :
    TemperedTable (tableFromSchmidt V embed embedding kir inj v hv shell W values) :=
  tempered_of_schmidt _ V ht

variable (H : TemperedTable T)
include H

theorem special_size (hc : c = 1) (n : ℕ) : ‖T.a n‖ = (T.q⁻¹)^n := by
  have hp := zero_lt_one.trans H.residue
  have hb : ‖T.b‖ = T.q⁻¹ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (inv_pos.mpr hp).le).mp
    rw [← norm_pow,H.special hc,norm_pow,norm_inv,Complex.norm_of_nonneg hp.le]
  induction n with
  | zero => simp [T.zero]
  | succ n ih =>
    rw [T.special hc _ (by omega),show ((n+1:ℕ):ℤ)-1 = n by omega,norm_mul,hb,ih,pow_succ']

theorem newvector_envelope (n : ℤ) : ‖T.a n‖ ≤ newEnvelope T.q n := by
  by_cases hn : 0 ≤ n
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    by_cases h0 : c = 0
    · obtain ⟨α,β,ha,hb,he⟩ := H.circle h0
      rw [he]
      exact satake_envelope α β ha hb j
    simp only [newEnvelope,Int.natCast_nonneg,if_true,Int.toNat_natCast]
    by_cases h1 : c = 1
    · have hp := zero_lt_one.trans H.residue
      have hl : Real.sqrt T.q ≤ T.q := by
        rw [Real.sqrt_le_iff]
        exact ⟨hp.le,by nlinarith [H.residue]⟩
      rw [special_size T H h1]
      refine le_trans (pow_le_pow_left₀ (inv_pos.mpr hp).le
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) hl |>.trans_eq (one_div _)
          |>.trans' (one_div _).symm.le) j) ?_
      exact le_mul_of_one_le_left (by positivity) (by simp)
    by_cases hj : j = 0
    · simp [hj,T.zero]
    rw [T.deep (by omega) _ (by omega),norm_zero]
    positivity
  rw [T.neg n (by omega),norm_zero,newEnvelope,if_neg hn]

theorem old_bounds : ‖oldFirst T‖ ≤ 2 ∧ ‖oldSecond T‖ ≤ 1 := by
  have hp := zero_lt_one.trans H.residue
  have hs : 1 < Real.sqrt T.q := by
    rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _),one_pow,Real.sq_sqrt hp.le]
    exact H.residue
  have e : T.a 1 = oldFirst T := by
    have he := old_recurrence T 1
    rw [show (1:ℤ)-2 = -1 by decide,T.neg (-1) (by decide),sub_self,T.zero,mul_one,mul_zero,
      add_zero,if_neg one_ne_zero,sub_eq_zero] at he
    exact he
  constructor
  · rw [← e]
    refine (newvector_envelope T H 1).trans ?_
    simpa [newEnvelope,one_add_one_eq_two] using
      mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) (inv_lt_one_of_one_lt₀ hs).le
  unfold oldSecond
  split
  · rw [norm_inv,Complex.norm_of_nonneg hp.le]
    exact (inv_lt_one_of_one_lt₀ H.residue).le
  simp

end QuadraticTwists.Hilbert.Hecke
