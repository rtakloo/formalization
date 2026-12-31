import Manin.UnitaryGamma
import Manin.UnitaryTest

/-! A09. Local data for the standard tensor. At complex places the
absolute value in the norm is the square of the ordinary radius. -/

namespace Manin
open NumberField MeasureTheory
open scoped Classical nonZeroDivisors Real

variable {K : Type} [Field K] [NumberField K]

/-- Matching on all infinite components together, with the finite component one. -/
def UnitaryMatches (χ : NarrowIdele K →* ℂ) (d : UnitaryArchData K) : Prop :=
  ∀ x : NarrowIdele K, x.val.2 = 1 →
    let y := InfiniteAdeleRing.ringEquiv_mixedSpace K x.val.1
    χ x = (∏ v, (Real.sign (y.1 v) : ℂ) ^ (d.parity v).toNat *
      ((|y.1 v| : ℝ) : ℂ) ^ (Complex.I * d.realShift v)) *
      ∏ v, (y.2 v / (‖y.2 v‖ : ℂ)) ^ d.angular v *
        ((‖y.2 v‖ ^ 2 : ℝ) : ℂ) ^ (Complex.I * d.complexShift v)

noncomputable def unitaryRealIntegral (δ : Bool) (t : ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, (Real.sign x : ℂ) ^ δ.toNat * unitaryRealGaussian δ x *
    ((|x| : ℝ) : ℂ) ^ (s + Complex.I * t) / ((|x| : ℝ) : ℂ)

noncomputable def unitaryComplexIntegral (m : ℤ) (t : ℝ) (s : ℂ) : ℂ :=
  ∫ z : ℂ, (z / (‖z‖ : ℂ)) ^ m * unitaryComplexGaussian m z *
    ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s + Complex.I * t) * 2 / ((‖z‖ ^ 2 : ℝ) : ℂ)

/-- Radial Gaussian integrals of Tate §2.5 in the conventions dx/|x|
and 2 dx dy / r². Only the region of absolute convergence is needed. -/
def UnitaryMellin : Prop :=
  ∀ s : ℂ, 1 < s.re →
    (∀ (δ : Bool) (t : ℝ), (∫ x : ℝ, ((|x| : ℝ) : ℂ) ^ δ.toNat *
      (Real.exp (-π * x ^ 2) : ℂ) * ((|x| : ℝ) : ℂ) ^ (s + Complex.I * t) /
        ((|x| : ℝ) : ℂ)) = Complex.Gammaℝ (s + δ.toNat + Complex.I * t)) ∧
    (∀ (m : ℤ) (t : ℝ), (∫ z : ℂ, (‖z‖ : ℂ) ^ m.natAbs *
      (Real.exp (-2 * π * ‖z‖ ^ 2) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s + Complex.I * t) *
        2 / ((‖z‖ ^ 2 : ℝ) : ℂ)) =
          (π : ℂ) * Complex.Gammaℂ (s + (m.natAbs : ℂ) / 2 + Complex.I * t))

noncomputable def unitaryArchIntegral (d : UnitaryArchData K) (s : ℂ) : ℂ :=
  (∏ v, unitaryRealIntegral (d.parity v) (d.realShift v) s) *
  (∏ v, unitaryComplexIntegral (d.angular v) (d.complexShift v) s)

theorem unitary_mellin (d : UnitaryArchData K) (hm : UnitaryMellin)
    {s : ℂ} (hs : 1 < s.re) : unitaryArchIntegral d s = unitaryGamma d s := by
  obtain ⟨hr, hc⟩ := hm s hs
  unfold unitaryArchIntegral unitaryGamma
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    simpa only [unitaryRealIntegral, unitary_real_phase] using hr (d.parity v) (d.realShift v)
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [← hc]
    unfold unitaryComplexIntegral
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z = 0
    · simp [hz]
    · rw [unitary_complex_phase _ hz]

end Manin
