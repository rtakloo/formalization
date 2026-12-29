import HilbertMixedPhase
import HilbertMixedRealFourier

/-! §25. Translation of the positive Fourier integral in the
regular real cell contributes a unit character at the negative offset. -/
namespace QuadraticTwists.Hilbert.Hecke
open Complex MeasureTheory

theorem mixed_signed_fiber (n : ℕ) (hf : MixedFourierLaw n) (even : Even (n+1))
    (z t : ℝ) (hz : 0 < z) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      (∫ b : ℝ, charOne b * realProjector n (mixedMatrix z (some t) b)) =
        c * mixedRealValue n (mixedRatio z t) := by
  obtain ⟨a,ha,h⟩ := mixed_phase n z t hz
  let d := mixedOffset z t
  let u := mixedRatio z t
  let f := fun y : ℝ => charOne y * realProjector n (mixedMatrix u none y)
  refine ⟨a * charOne (-d),by rw [norm_mul,ha,char_norm,one_mul],?_⟩
  have hc (b : ℝ) : charOne b = charOne (-d) * charOne (b+d) := by
    unfold charOne
    rw [← exp_add,ofReal_add,ofReal_neg]
    congr 1
    ring
  have he (b : ℝ) : charOne b * realProjector n (mixedMatrix z (some t) b) =
      (a * charOne (-d)) * f (b+d) := by
    unfold f u d
    rw [h,mixed_real_identity,if_pos (mixed_ratio_pos hz t),hc b]
    unfold d
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_add_right_eq_self f d]
  exact congrArg _ (mixed_real_fourier n hf even u)

end QuadraticTwists.Hilbert.Hecke
