import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Manuscript v1.tex §22, lines 5053–5056: "If this product is `-1`,
every central twist in the family vanishes", and §30, line 7038: "In
each negative pattern all values vanish".

Unitary normalization, finite `L`-function, center `1/2`. For
`π = ρ ⊗ χ` of weights `k_v` the archimedean factor is
`∏_v Γ_ℂ(s + (k_v-1)/2)`, which has no pole or zero on `Re s = 1/2`.
The functional equation is used on that line only. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Finset

/-- The completed archimedean and conductor factor is nonzero at the center. -/
theorem central_factor_ne_zero {V : Type} [Fintype V] (k : V → ℕ) (hk : ∀ v, 1 ≤ k v)
    (N : ℝ) (hN : 0 < N) :
    (N:ℂ)^((1/2:ℂ)/2) * ∏ v, Complex.Gammaℂ (1/2 + ((k v:ℂ) - 1)/2) ≠ 0 := by
  refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun v _ => ?_)
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hN.ne')]
    exact Complex.exp_ne_zero _
  · have re : 0 < ((1/2:ℂ) + ((k v:ℂ) - 1)/2).re := by
      rw [show (1/2:ℂ) + ((k v:ℂ) - 1)/2 = (((k v:ℝ)/2 : ℝ):ℂ) by push_cast; ring,
        Complex.ofReal_re]
      have : (1:ℝ) ≤ k v := by exact_mod_cast hk v
      linarith
    have tp : (2 * (Real.pi:ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos re)
    rw [Complex.cpow_def_of_ne_zero tp]
    exact Complex.exp_ne_zero _

/-- Negative global sign forces the central value to vanish. -/
theorem central_sign_vanishing {V : Type} [Fintype V] (k : V → ℕ) (hk : ∀ v, 1 ≤ k v)
    (N : ℝ) (hN : 0 < N) (L : ℂ → ℂ) (ε : ℂ) (sign : ε = -1)
    (fe : ∀ s : ℂ, s.re = 1/2 →
      (N:ℂ)^(s/2) * (∏ v, Complex.Gammaℂ (s + ((k v:ℂ) - 1)/2)) * L s =
      ε * ((N:ℂ)^((1-s)/2) * (∏ v, Complex.Gammaℂ ((1-s) + ((k v:ℂ) - 1)/2)) * L (1-s))) :
    L (1/2) = 0 := by
  have h := fe (1/2) (by
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring,Complex.ofReal_re])
  rw [show (1:ℂ) - 1/2 = 1/2 by ring,sign] at h
  have ne := central_factor_ne_zero k hk N hN
  have two : (2:ℂ) * ((N:ℂ)^((1/2:ℂ)/2) * (∏ v, Complex.Gammaℂ (1/2 + ((k v:ℂ) - 1)/2)) *
      L (1/2)) = 0 := by
    linear_combination h
  have z := (mul_eq_zero.mp two).resolve_left two_ne_zero
  exact (mul_eq_zero.mp z).resolve_left ne

/-- The form with the root number given by the product of local signs as in (sign) and
(clas): a pattern whose integer sign product is `-1` has vanishing central value. -/
theorem pattern_sign_vanishing {V : Type} [Fintype V] (k : V → ℕ) (hk : ∀ v, 1 ≤ k v)
    (N : ℝ) (hN : 0 < N) (L : ℂ → ℂ) (S : Finset ℕ) (e : ℤ) (η : ℕ → ℤ)
    (neg : e * ∏ p ∈ S, η p = -1)
    (fe : ∀ s : ℂ, s.re = 1/2 →
      (N:ℂ)^(s/2) * (∏ v, Complex.Gammaℂ (s + ((k v:ℂ) - 1)/2)) * L s =
      ((e * ∏ p ∈ S, η p : ℤ):ℂ) *
        ((N:ℂ)^((1-s)/2) * (∏ v, Complex.Gammaℂ ((1-s) + ((k v:ℂ) - 1)/2)) * L (1-s))) :
    L (1/2) = 0 :=
  central_sign_vanishing k hk N hN L _ (by rw [neg]; push_cast; ring) fe

end QuadraticTwists.Hilbert.Hecke
