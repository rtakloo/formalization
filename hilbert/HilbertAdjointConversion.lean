import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Ring

/-! §29, v1 lines 6716–6760, with the definitions at 5396–5401 and 5427–5449.
The norm formula after good and real adjoint cancellation is an open input.
No local adjoint factor at S is assumed independent of the representation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Finset

variable {V P ι : Type*} [Fintype V]

/-- Multiply the deleted adjoint factors back into the normalized local norms. -/
theorem adjoint_deleted_cancel (S : Finset P) (A z₁ z₂ : P → ℝ)
    (ha : ∀ p ∈ S, A p ≠ 0) :
    (∏ p ∈ S, A p) * (∏ p ∈ S, z₂ p / (z₁ p * A p)) =
      (∏ p ∈ S, z₂ p) / (∏ p ∈ S, z₁ p) := by
  rw [← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [← div_div, mul_div_cancel₀ _ (ha p hp)]

/-- Algebraic conversion on the chosen event. Here ρ₂ is the squared global
scalar, Δ is √D, L and Z are the incomplete adjoint and incomplete zeta at
one and two respectively, and ζ is the complete finite zeta at two.
The same field constants work for every event and every set of places. -/
theorem adjoint_event_conversion (s : Finset ι) (S : Finset P) (k : V → ℕ)
    (c₁ Δ ζ Z : ℝ) (z₁ z₂ : P → ℝ) (ρ₂ L : ι → ℝ) (A : ι → P → ℝ)
    (hc : 0 < c₁) (hΔ : 0 < Δ) (hζ : 0 < ζ)
    (hz : ζ = Z * ∏ p ∈ S, z₂ p)
    (ha : ∀ i ∈ s, ∀ p ∈ S, A i p ≠ 0)
    (hn : ∀ i ∈ s, 1 = c₁ * ρ₂ i *
      (∏ v, Real.Gamma (k v) / (4 * Real.pi) ^ k v) *
      (L i * ∏ p ∈ S, A i p) * (∏ p ∈ S, z₂ p / (z₁ p * A i p))) :
    ∀ i ∈ s, ρ₂ i / (Δ * (∏ p ∈ S, z₁ p) *
        (∏ v, ((k v : ℝ) - 1) / (4 * Real.pi) *
          ((4 * Real.pi) ^ k v / Real.Gamma (k v)))) * (L i / Z) =
      ((4 * Real.pi) ^ Fintype.card V / (c₁ * Δ * ζ)) /
        (∏ v, ((k v : ℝ) - 1)) := by
  intro i hi
  have h := hn i hi
  rw [mul_assoc _ (L i * _), mul_assoc (L i), adjoint_deleted_cancel S _ _ _ (ha i hi)] at h
  have hZ : Z ≠ 0 := by
    intro e
    rw [e, zero_mul] at hz
    exact hζ.ne' hz
  have eq : ρ₂ i / (Δ * (∏ p ∈ S, z₁ p) *
        (∏ v, ((k v : ℝ) - 1) / (4 * Real.pi) *
          ((4 * Real.pi) ^ k v / Real.Gamma (k v)))) * (L i / Z) *
        (c₁ * Δ * ζ) =
      ((4 * Real.pi) ^ Fintype.card V / (∏ v, ((k v : ℝ) - 1))) * 1 := by
    conv => rhs; rhs; rw [h]
    rw [hz, prod_mul_distrib, prod_div_distrib, prod_const, card_univ,
      prod_div_distrib, prod_div_distrib]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    conv => rhs; rw [← one_mul (_ * _)]; lhs; rw [← mul_inv_cancel₀ hZ]
    conv => rhs; rw [← one_mul (_ * _)]; lhs; rw [← mul_inv_cancel₀ hΔ.ne']
    ring
  rw [mul_one] at eq
  rw [div_right_comm]
  exact (eq_div_iff (mul_ne_zero (mul_ne_zero hc.ne' hΔ.ne') hζ.ne')).mpr eq

end QuadraticTwists.Hilbert.Density
