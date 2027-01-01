import Manin.BranchEstimate
import Mathlib.Data.Fintype.BigOperators

/-! §§20 and 35, v1 lines 5673–5689 and 7915–7918. At one rational prime
the integral mass stays fixed, the omitted mass is discarded, and each
retained contact receives the integral mass divided by the prime.

The estimate assumes the three local mass bounds and a bound on the number
of retained types. Its application to measures requires the common normalized
laws on the retained types. The complementary box estimate and the expansion
over sets of changed primes belong to the product argument. -/

namespace Manin

/-- The tags `none`, `some none` and `some (some t)` encode the integral block,
the omitted block and the single transverse contact of type `t`, respectively. -/
def unitaryContactMass {T : Type*} (k o : ℝ) (m : T → ℝ) : Option (Option T) → ℝ
  | none => k
  | some none => o
  | some (some t) => m t

/-- The new masses on the same tags. The conditional law within each retained
tag is held fixed in the application. -/
noncomputable def unitaryReplacementMass {T : Type*} (p k : ℝ) : Option (Option T) → ℝ :=
  unitaryContactMass k 0 (fun _ ↦ k / p)

/-- The full sum of absolute mass differences, with no factor of one half.
The constants control the first-contact, integral and omitted masses respectively. -/
theorem unitary_contact_variation {T : Type*} [Fintype T] {p k o C D E : ℝ} {d : ℕ}
    (m : T → ℝ) (hp : 1 ≤ p) (hd : Fintype.card T ≤ d)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hk : |k - 1| ≤ D * p⁻¹ ^ 2) (ho : |o| ≤ E * p⁻¹ ^ 2)
    (hm : ∀ t, |m t - p⁻¹| ≤ C * (p⁻¹ * Real.sqrt p⁻¹)) :
    ∑ a, |unitaryContactMass k o m a - unitaryReplacementMass p k a| ≤
      (E + (d : ℝ) * (C + D)) * p ^ (-(1 + (1 / 2 : ℝ))) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hr : 0 ≤ p⁻¹ := (inv_pos.mpr hp').le
  have hr' : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have hs := sq_le_mul_sqrt hr hr'
  have ht (t : T) : |m t - k / p| ≤ (C + D) * (p⁻¹ * Real.sqrt p⁻¹) := by
    refine (abs_sub_le _ p⁻¹ _).trans ?_
    rw [abs_sub_comm p⁻¹, div_eq_mul_inv, ← sub_one_mul, abs_mul, abs_of_nonneg hr, add_mul]
    refine add_le_add (hm t) ?_
    calc
      _ ≤ (D * p⁻¹ ^ 2) * p⁻¹ := mul_le_mul_of_nonneg_right hk hr
      _ ≤ D * p⁻¹ ^ 2 := mul_le_of_le_one_right (mul_nonneg hD (sq_nonneg _)) hr'
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hD
  rw [← inv_mul_sqrt_inv_eq_rpow hp', add_mul, mul_assoc]
  simp only [Fintype.sum_option, unitaryReplacementMass, unitaryContactMass, sub_self,
    abs_zero, zero_add, sub_zero]
  refine add_le_add (ho.trans (mul_le_mul_of_nonneg_left hs hE)) ?_
  calc
    _ ≤ ∑ _ : T, (C + D) * (p⁻¹ * Real.sqrt p⁻¹) := Finset.sum_le_sum fun t _ ↦ ht t
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
        (mul_nonneg (add_nonneg hC hD) (mul_nonneg hr (Real.sqrt_nonneg _)))

end Manin
