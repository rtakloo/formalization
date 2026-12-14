import QuadraticTwists.TaperFourier
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! # Integrable Fourier inversion in the taper convention -/
noncomputable section
namespace QuadraticTwists.Typical
open Real MeasureTheory
open scoped FourierTransform ContDiff


def compactSchwartz (f : ℝ → ℂ) (hd : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    SchwartzMap ℝ ℂ where
  toFun := f
  smooth' := hd
  decay' := by
    intro k n
    let G := fun x : ℝ => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
    have hc : Continuous G :=
      (continuous_id.norm.pow k).mul (hd.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).norm
    have he : HasCompactSupport G :=
      HasCompactSupport.mul_left (hs.iteratedFDeriv (𝕜 := ℝ) n).norm
    obtain ⟨C,hC⟩ := (he.isCompact_range hc).bddAbove
    exact ⟨C,fun x => hC (Set.mem_range_self x)⟩

/-- Mathlib uses frequency 2πu. Scaling the test function first gives
the angular frequency convention of the mollifier, with no Jacobian
left outside the final integral. -/
theorem inversion : Inversion := by
  intro w hd hs
  have hπ : 2*π ≠ 0 := by positivity
  let f := fun x : ℝ => (w (2*π*x):ℂ)
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (hd.comp (contDiff_const.mul contDiff_id))
  have hc : HasCompactSupport f :=
    (hs.comp_homeomorph (Homeomorph.mulLeft₀ (2*π) hπ)).comp_left Complex.ofReal_zero
  let F := compactSchwartz f hf hc
  have hF : Integrable (𝓕 f) := (SchwartzMap.fourierTransformCLM ℂ F).integrable
  have hinv : 𝓕⁻ (𝓕 f) = f := hf.continuous.fourier_inversion F.integrable hF
  refine ⟨𝓕 f,hF,?_⟩
  intro t
  have he : (w t:ℂ) = f (t/(2*π)) := by unfold f; rw [mul_div_cancel₀ _ hπ]
  rw [he,← congrFun hinv (t/(2*π)),Real.fourierIntegralInv_eq']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  have hi : 2 * π * inner u (t / (2*π)) = u*t := by
    rw [RCLike.inner_apply]
    simp only [starRingEnd_apply,star_trivial]
    field_simp
    ring
  dsimp only
  rw [hi,smul_eq_mul,mul_comm]

end QuadraticTwists.Typical
