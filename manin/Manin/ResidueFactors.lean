import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! §3, Lemma 3.3. Reassemble the finite factors omitted from each
residue and identify the correcting masses with inverse local zeta factors.
The empty prime family gives the local factor one at infinity. -/

namespace Manin

variable {I S : Type*} [Fintype I] [Fintype S] {c ρ : I → ℂ} {ζ : I → S → ℂ}

/-- Regroup by place after inserting the omitted factors in each residue. -/
theorem combine_residue_factors (hc : ∀ j, c j = ρ j * ∏ s, (ζ j s)⁻¹)
    (g : S → ℂ) (b L : ℂ) :
    (∏ s, g s) * (b * (∏ j, c j) * L) =
      (∏ j, ρ j) * ((∏ s, (g s / (∏ j, ζ j s))) * b) * L := by
  simp_rw [hc]
  rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun j s => (ζ j s)⁻¹),
    Finset.prod_div_distrib]
  simp_rw [Finset.prod_inv_distrib, div_eq_mul_inv]
  ac_rfl

/-- A missing coordinate or a character with zero mean kills the limit. -/
theorem zero_residue_factors (hc : ∃ j, c j = 0) (g : S → ℂ) (b L : ℂ) :
    (∏ s, g s) * (b * (∏ j, c j) * L) = 0 := by
  obtain ⟨j, hj⟩ := hc
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero, zero_mul, mul_zero]

variable {P : Type*} [Fintype P]

/-- The local zeta value at one with the primes above a place indexed by P. -/
noncomputable def localZetaFactor (N : P → ℝ) : ℝ :=
  ∏ p, (1 - (N p)⁻¹)⁻¹

theorem localZetaFactor_empty [IsEmpty P] (N : P → ℝ) : localZetaFactor N = 1 := by
  simp [localZetaFactor]

theorem localZetaFactor_pos {N : P → ℝ} (hN : ∀ p, 1 < N p) : 0 < localZetaFactor N :=
  Finset.prod_pos fun p _ => inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hN p)))

theorem correction_eq_inv_localZetaFactor (N : P → ℝ) :
    (∏ p, (1 - (N p : ℂ)⁻¹)) = (localZetaFactor N : ℂ)⁻¹ := by
  simp only [localZetaFactor, Finset.prod_inv_distrib, Complex.ofReal_inv, Complex.ofReal_prod,
    Complex.ofReal_sub, Complex.ofReal_one, inv_inv]

theorem prod_corrections_eq_inv_prod {P : I → Type*} [∀ j, Fintype (P j)]
    (N : ∀ j, P j → ℝ) :
    (∏ j, ∏ p, (1 - (N j p : ℂ)⁻¹)) = (∏ j, (localZetaFactor (N j) : ℂ))⁻¹ := by
  simp_rw [correction_eq_inv_localZetaFactor, Finset.prod_inv_distrib]

end Manin
