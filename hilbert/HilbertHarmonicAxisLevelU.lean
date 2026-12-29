import HilbertHarmonicAxisGood
import HilbertHarmonicAxisPattern

/-! §30, lines 7031–7035. At original level primes away from the
twisting modulus the U sum omits the dilation coset. The classical
scalar and the twisted scalar are compared before coefficient division. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Complex Filter
open scoped Classical
set_option maxHeartbeats 1800000
local notation "Q" => TraceQuotient ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

/-- U acts by l after division of the finite sum by sqrt(p). -/
theorem harmonic_level_U_translate (n p : ℕ) (hp : 0 < p) (φ : Q → ℂ) (l : ℂ)
    (eigen : ∀ x : Q,
      (∑ j ∈ Finset.range p, φ (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by positivity)) x)) = (Real.sqrt p : ℂ) * l * φ x) :
    harmonicTranslateLaw (harmonicUpperAxis n φ) p 0
      ((p:ℂ)^n * (Real.sqrt p : ℂ) * l) := by
  intro z hz
  have hr : (p:ℝ) ≠ 0 := by positivity
  have hc : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq (j : ℕ) : 0 < ((z+j)/p).im := by simp; positivity
  have h (j : ℕ) :
      φ (quotientRight (diagonalPGL ℚ).range (harmonicGoodRep j p (by positivity))
        (q (harmonicRealLift (z-I)))) =
      ((z.im:ℂ)/p)^(n+1) * harmonicUpperAxis n φ ((z+j)/p) := by
    rw [harmonic_good_project _ _ _ z _ hz (hq j)
        (by simp [div_mul_cancel₀ _ hr]) (by simp [div_mul_cancel₀ _ hr]),
      harmonic_good_weight n φ _ (hq j)]
    simp
  have he := eigen (q (harmonicRealLift (z-I)))
  simp_rw [h] at he
  rw [← Finset.mul_sum, harmonic_good_weight n φ z hz] at he
  rw [zero_mul, add_zero]
  apply mul_left_cancel₀ (show (z.im:ℂ)^(n+1) / (p:ℂ)^n ≠ 0 by
    exact div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hz.ne')) (pow_ne_zero _ hc))
  convert he using 1 <;> simp only [div_pow,pow_succ] <;> field_simp; ring

/-- The two conclusions are the second alternative of harmonic_pattern_coeff.
The original coefficients are normalized by their first coefficient.
The two finite sums are stated at the Steinberg scalar minus the
Atkin--Lehner sign divided by sqrt(p), with the unramified twist on the second. -/
theorem harmonic_level_U_pair (n p : ℕ) (hp : p.Prime)
    (φ ψ : Q → ℂ) (η : ℤˣ) {d : ℕ} (χ : DirichletCharacter ℂ d) (hd : ¬ p ∣ d)
    (per : Function.Periodic (harmonicUpperAxis n φ) 1)
    (hol : DifferentiableOn ℂ (harmonicUpperAxis n φ) {z | 0 < z.im})
    (hz : ZeroAtFilter (comap Complex.im atTop) (harmonicUpperAxis n φ))
    (first : harmonicQCoefficient (harmonicUpperAxis n φ) 0 ≠ 0)
    (orig : ∀ x : Q,
      (∑ j ∈ Finset.range p, φ (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x)) = -(η.val:ℂ) * φ x)
    (tw : ∀ x : Q,
      (∑ j ∈ Finset.range p, ψ (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x)) = χ p * (-(η.val:ℂ)) * ψ x) :
    let e := (p:ℂ)^n * (-(η.val:ℂ))
    let c := fun m => harmonicAxisPositive (harmonicUpperAxis n φ) m /
      harmonicQCoefficient (harmonicUpperAxis n φ) 0
    c 1 = 1 ∧ (χ p * e ≠ 0) ∧ (∀ m : ℕ, 0 < m → c (p*m) = e * c m) ∧
      harmonicTranslateLaw (harmonicUpperAxis n ψ) p 0 (χ p * e) := by
  intro e c
  have h (f : Q → ℂ) (u : ℂ)
      (hs : ∀ x : Q, (∑ j ∈ Finset.range p, f (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x)) = u * f x) :
      harmonicTranslateLaw (harmonicUpperAxis n f) p 0 ((p:ℂ)^n * u) := by
    have hne : (Real.sqrt p : ℂ) ≠ 0 := by
      exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)).ne'
    have he := harmonic_level_U_translate n p hp.pos f (u / (Real.sqrt p : ℂ))
      (by intro x; rw [hs, mul_div_cancel₀ _ hne])
    rwa [mul_assoc, mul_div_cancel₀ _ hne] at he
  refine ⟨div_self first, ?_, ?_, ?_⟩
  · have hχ : χ p ≠ 0 := ((ZMod.isUnit_prime_iff_not_dvd hp).mpr hd).map χ |>.ne_zero
    have hη : (η.val:ℂ) ≠ 0 := by exact_mod_cast η.ne_zero
    exact mul_ne_zero hχ (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
      (neg_ne_zero.mpr hη))
  · intro m hm
    have ht := harmonic_translate_equation _ per hol hz p hp.pos _ _ (h φ _ orig) m hm
    simp only [zero_mul, add_zero] at ht
    dsimp [c,e]
    rw [ht,mul_div_assoc]
  · rw [show χ p * e = (p:ℂ)^n * (χ p * (-(η.val:ℂ))) by unfold e; ring]
    exact h ψ _ tw

end QuadraticTwists.Hilbert.Hecke
