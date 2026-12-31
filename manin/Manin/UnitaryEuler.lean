import Manin.UnitaryZeta

/-! A08. The finite Euler product for additional omitted primes is
entire and nonvanishing throughout the open right half-plane. -/

namespace Manin

open NumberField
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-- Each extra prime contributes once, regardless of its exponent in Q. -/
noncomputable def unitaryEuler (q Q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (s : ℂ) : ℂ :=
  ∏ P ∈ unitaryExtra q Q, (1 - narrowIdealWeight χ (primeToIdealOfPrime P) *
    (idealNorm (primeToIdealOfPrime P) : ℂ) ^ (-s))

theorem unitaryEuler_diff (q Q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) :
    Differentiable ℂ (unitaryEuler q Q χ) := by
  unfold unitaryEuler
  apply Differentiable.finset_prod
  intro P _
  refine (differentiable_const _).sub ((differentiable_const _).mul ?_)
  exact differentiable_id.neg.const_cpow
    (.inl (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (one_le_idealNorm _)).ne'))

theorem unitaryEuler_ne (q Q : (Ideal (𝓞 K))⁰) {χ : NarrowIdele K →* ℂ}
    (hn : ∀ x, ‖χ x‖ = 1) {s : ℂ} (hs : 0 < s.re) :
    unitaryEuler q Q χ s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro P _
  have hp : 1 < idealNorm (primeToIdealOfPrime P) :=
    one_lt_placeNorm (fun _ => narrowPlace P) 0
  apply sub_ne_zero.mpr
  intro he
  have h := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_one, norm_mul, unitary_weight_norm hn, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp), Complex.neg_re] at h
  exact (Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hs)).ne h.symm

end Manin
