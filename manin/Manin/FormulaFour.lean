import Manin.Removal
import Manin.ComplexTranslate

/-! §4, p. 27. (4.1) with real height tests implies (4) for complex
height tests on the same family of translates. -/

namespace Manin

open Filter Topology MeasureTheory

variable {P A V ι : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    {D : CountingData P A V} {dt : Measure V} {l : Filter ι} {t : ι → V}

/-- Equation (4) along a family of radii and directions. The adelic
measure is initially the Brauer restriction, before the closure argument. -/
def Formula4Along (D : CountingData P A V) (dt : Measure V) (κ : V →L[ℝ] ℝ)
    (l : Filter ι) (B : ι → ℝ) (u : ι → V) : Prop :=
  ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
    Tendsto (fun i => (∑' x, φ (D.adelic x) * ψ (D.multiheight x - Real.log (B i) • u i)) /
      ((B i ^ κ (u i) : ℝ) : ℂ)) l
      (𝓝 ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * (∫ w, ψ w * (Real.exp (κ w) : ℂ) ∂dt)))

variable [BorelSpace V] [IsFiniteMeasureOnCompacts dt] {κ : V →L[ℝ] ℝ}

/-- The two real tests can use different smoothing measures, since their
limits are applied only after the smoothing has been removed. -/
theorem tendsto_complexWeight (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (ht : TranslatedAlong D dt l t) {φ : A → ℂ} {g : V → ℂ}
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun i => ∑' x, complexWeight D φ g (t i) x) l
      (𝓝 ((D.beta : ℂ) * (∫ a, φ a ∂D.omega) * (∫ w, g w ∂dt))) := by
  have hr := ht φ (fun w => (g w).re) hφ (Complex.continuous_re.comp hg)
    (hc.comp_left (g := Complex.re) Complex.zero_re)
  have hi := ht φ (fun w => (g w).im) hφ (Complex.continuous_im.comp hg)
    (hc.comp_left (g := Complex.im) Complex.zero_im)
  have hv := hr.add (hi.mul_const Complex.I)
  rw [mul_assoc _ _ Complex.I, ← mul_add, integral_parts (hg.integrable_of_hasCompactSupport hc)] at hv
  exact hv.congr' (Eventually.of_forall fun i => (tsum_complexWeight_parts hh φ hc (t i)).symm)

theorem formula4Along_of_translated (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    {B : ι → ℝ} {u : ι → V} (hB : Tendsto B l atTop)
    (ht : TranslatedAlong D dt l (fun i => Real.log (B i) • u i)) :
    Formula4Along D dt κ l B u := by
  intro φ ψ hφ hψ hc
  refine (tendsto_complexWeight hh ht hφ (continuous_exp_test κ hψ)
    (compact_exp_test κ hc)).congr' ?_
  filter_upwards [hB.eventually (eventually_gt_atTop (1 : ℝ))] with i hi
  exact tsum_complexWeight_exp κ hh φ ψ hi (u i)

end Manin
