import HilbertHarmonicAxisGood
import HilbertHarmonicTwistU

/-! §22, lines 5100–5107. Realize the additive twist by right translation
at the finite adeles on the rational quotient. The Gauss sum is unnormalized. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Complex Function.Periodic Filter
open scoped Classical
local notation "Q" => TraceQuotient ℚ
set_option maxHeartbeats 1000000

variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
  (n : ℕ) (φ : Q → ℂ)

def harmonicFiniteGauss (x : Q) : ℂ :=
  ∑ j : ZMod d, χ j * φ (quotientRight (diagonalPGL ℚ).range
    (harmonicGoodRep ((j.val:ℚ)/d) 1 one_ne_zero) x)

theorem harmonic_finite_gauss_lift (z : ℂ) (hz : 0 < z.im) :
    harmonicUpperAxis n (harmonicFiniteGauss χ φ) z =
      ∑ j : ZMod d, χ j * harmonicUpperAxis n φ (z + (j.val:ℂ)/d) := by
  unfold harmonicUpperAxis harmonicFiniteGauss
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  generalize j.val = k
  have hi : (z + (k:ℂ)/d).im = z.im := by simp [Complex.div_im]
  have hr : (z + (k:ℂ)/d).re * ((1:ℚ):ℝ) = z.re + ((((k:ℚ)/d : ℚ)):ℝ) := by
    push_cast
    simp
  rw [harmonic_good_project _ _ _ z _ hz (hi.symm ▸ hz : 0 < (z + (k:ℂ)/d).im) hr (by simp [hi]), hi]
  ring

theorem harmonic_finite_gauss_series (hχ : χ.IsPrimitive)
    (per : Function.Periodic (harmonicUpperAxis n φ) 1)
    (hol : DifferentiableOn ℂ (harmonicUpperAxis n φ) {z | 0 < z.im})
    (hc : ZeroAtFilter (comap Complex.im atTop) (harmonicUpperAxis n φ))
    (z : ℂ) (hz : 0 < z.im) :
    HasSum (fun m : ℕ => χ⁻¹ m *
      (gaussSum χ ZMod.stdAddChar * harmonicTaylor (harmonicUpperAxis n φ) m) *
      qParam 1 z ^ m) (harmonicUpperAxis n (harmonicFiniteGauss χ φ) z) := by
  rw [harmonic_finite_gauss_lift χ n φ z hz]
  exact harmonic_gauss_upper χ hχ _ _ (harmonic_taylor_expansion _ per hol hc) z hz

theorem harmonic_finite_gauss_U (hχ : χ.IsPrimitive)
    (per : Function.Periodic (harmonicUpperAxis n φ) 1)
    (hol : DifferentiableOn ℂ (harmonicUpperAxis n φ) {z | 0 < z.im})
    (hc : ZeroAtFilter (comap Complex.im atTop) (harmonicUpperAxis n φ))
    (p : ℕ) (hp : p.Prime) (hd : p ∣ d) :
    harmonicTranslateLaw (harmonicUpperAxis n (harmonicFiniteGauss χ φ)) p 0 0 :=
  harmonic_twisted_U χ⁻¹ _ (fun m => gaussSum χ ZMod.stdAddChar *
    harmonicTaylor (harmonicUpperAxis n φ) m)
    (harmonic_finite_gauss_series χ n φ hχ per hol hc) p hp hd

end QuadraticTwists.Hilbert.Hecke
