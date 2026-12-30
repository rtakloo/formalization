import Manin.Progression
import Manin.RayClassCount
import Mathlib.Data.Nat.Totient

/-! Step 1 of Lemma 3.3 for positive integer norms prime to q.
The residue is the Euler product with exactly the primes dividing q
removed, including the empty product for q = 1. -/

namespace Manin

open MeasureTheory Topology Filter

variable (q : ℕ) [NeZero q]

theorem rational_residue :
    (Fintype.card (ZMod q)ˣ : ℝ) / q = ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  rw [ZMod.card_units_eq_totient, h, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]

theorem rayClassCount_coprime :
    RayClassCount (coprimeWindow q) (coprimeClass q) (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) := by
  intro j
  have hn : (Fintype.card (ZMod q)ˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← rational_residue, div_right_comm, div_self hn]
  exact tendsto_coprimeClass_count j

/-- The log-interval series tested against an arbitrary compactly supported
continuous complex function. The character need not be primitive. -/
theorem tendsto_coprime_series (χ : (ZMod q)ˣ →* ℂ) [Decidable (χ = 1)]
    {ψ : ℝ → ℂ} (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    (∀ t : ℝ, Summable fun n : {n : ℕ // 1 ≤ n ∧ n.Coprime q} =>
      χ (coprimeClass q n) / (n.val : ℂ) * ψ (Real.log n.val - t)) ∧
    Tendsto (fun t : ℝ => ∑' n : {n : ℕ // 1 ≤ n ∧ n.Coprime q},
      χ (coprimeClass q n) / (n.val : ℂ) * ψ (Real.log n.val - t))
      atTop (𝓝 ((if χ = 1 then ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) : ℝ) : ℂ)
        else 0) * ∫ x, ψ x)) := by
  have hn (n : {n : ℕ // 1 ≤ n ∧ n.Coprime q}) : (1 : ℝ) ≤ n.val :=
    by exact_mod_cast n.property.1
  simpa only [Complex.ofReal_natCast] using
    tendsto_ray_class_series hn (mem_coprimeWindow q) (rayClassCount_coprime q) χ hc hk

end Manin
