import Manin.UnitaryEulerProduct
import Manin.UnitaryTest

/-! Normalized finite shells. Multiplicative volume of each local unit
group is one. At an omitted prime the integrand on this group is one. -/

namespace Manin

open NumberField
open scoped nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {χ : NarrowIdele K →* ℂ}

noncomputable def unitaryShell (χ : NarrowIdele K →* ℂ) (s : ℂ) (P : PrimeAway q) : ℂ :=
  let x := (narrow_uniformizer_exists P).choose
  ∑' n : ℕ, (χ x * (unitaryNorm x : ℂ) ^ s) ^ n

theorem unitary_shell_sum (hu : NarrowUnramified q χ) (hn : ∀ x, ‖χ x‖ = 1)
    {s : ℂ} (hs : 0 < s.re) (P : PrimeAway q) :
    unitaryShell χ s P = (1 - narrowIdealWeight χ (primeToIdealOfPrime P) *
      (idealNorm (primeToIdealOfPrime P) : ℂ) ^ (-s))⁻¹ := by
  let x := (narrow_uniformizer_exists P).choose
  have hx : NarrowUniformizer P x := (narrow_uniformizer_exists P).choose_spec
  have hp : 1 < idealNorm (primeToIdealOfPrime P) := one_lt_placeNorm (fun _ => narrowPlace P) 0
  have ht : χ x * (unitaryNorm x : ℂ) ^ s =
      narrowIdealWeight χ (primeToIdealOfPrime P) * (idealNorm (primeToIdealOfPrime P) : ℂ) ^ (-s) := by
    rw [unitary_weight_prime hu hx, unitaryNorm_uniformizer hx, Complex.ofReal_inv, Complex.cpow_neg,
      Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg (zero_le_one.trans hp.le)]
        exact Real.pi_pos.ne)]
  change (∑' n : ℕ, (χ x * (unitaryNorm x : ℂ) ^ s) ^ n) = _
  rw [ht]
  apply tsum_geometric_of_norm_lt_one
  rw [norm_mul, unitary_weight_norm hn, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hs)

theorem unitary_shell_product (hu : NarrowUnramified q χ) (hz : UnitaryFullZeta K)
    (hn : ∀ x, ‖χ x‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : PrimeAway q => unitaryShell χ s P) (unitarySeries q χ s) := by
  simp only [unitary_shell_sum hu hn (zero_lt_one.trans hs)]
  exact unitary_euler_product hz hn hs

end Manin
