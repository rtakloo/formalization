import HilbertMixedRatioIntegral

/-! §25. A common dilation of both variables preserves dz/z. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real

def mixedScaleProfile (a t z : ℝ) :=
  if 0 < z then upperDecay 4 (mixedRatio z t / a) / z else 0

theorem mixed_ratio_scale {a : ℝ} (ha : 0 < a) (t z : ℝ) (hz : 0 < z) :
    mixedRatio (a*z) (a*t) = mixedRatio z t / a := by
  unfold mixedRatio
  rw [mul_pow,mul_pow,← mul_add]
  field_simp
  ring

theorem mixed_radial_scale {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) :
    Integrable (mixedScaleProfile a t) ∧
    (∫ z, mixedScaleProfile a t z) ≤ 2*π * min 1 (|a*t|^(-(2:ℝ))) := by
  have he : mixedScaleProfile a t = fun z => a * mixedRadial 4 (a*t) (a*z) := by
    funext z
    simp only [mixedScaleProfile,mixedRadial,mul_pos_iff_of_pos_left ha]
    split
    · rename_i hz
      rw [mixed_ratio_scale ha t z hz]
      field_simp
      ring
    rw [mul_zero]
  obtain ⟨hi,hb⟩ := mixed_radial_integral (le_refl 4) (mul_ne_zero ha.ne' ht)
  rw [he]
  refine ⟨((integrable_comp_mul_left_iff _ ha.ne').mpr hi).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left _ a,abs_of_pos (inv_pos.mpr ha),
    smul_eq_mul,mul_inv_cancel_left₀ ha.ne']
  norm_num at hb ⊢
  exact hb

end QuadraticTwists.Hilbert.Hecke
