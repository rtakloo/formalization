import HilbertMixedRealMass

/-! §25. Two Cauchy majorants for the regular real orbit. The
first is uniform after integration. The second retains decay in t. -/
namespace QuadraticTwists.Hilbert.Hecke
open Real

theorem mixed_density_scale {a : ℝ} (ha : 0 < a) (z : ℝ) :
    density a⁻¹ 0 z = a / (a^2 + z^2) := by
  rw [density,add_zero]
  field_simp
  ring

theorem mixed_ratio_small {k z t : ℝ} (hk : 4 ≤ k) (hz : 0 < z) (ht : t ≠ 0) :
    upperDecay k (mixedRatio z t) / z ≤ density 1 0 z + density (t^2)⁻¹ 0 z := by
  let D := z^2+t^2
  have hd : 0 < D := by unfold D; positivity
  have hu := mixed_ratio_pos hz t
  have h := mixed_decay hk hu
  rw [abs_of_pos hu,div_le_iff₀ hu] at h
  refine (div_le_div_of_nonneg_right h hz.le).trans ?_
  have h1 : density 1 0 z = 1 / (1+z^2) := by simp [density]
  rw [h1,mixed_density_scale (sq_pos_of_ne_zero ht)]
  calc
    _ = D / (D^2+z^2) := by
      change 1 / (1+(z/D)^2) * (z/D) / z = _
      field_simp
      ring
    _ = z^2 / (D^2+z^2) + t^2 / (D^2+z^2) := by rw [← add_div]
    _ ≤ _ := by
      apply add_le_add
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : (z^2)^2 ≤ D^2 := by
          exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) _
        nlinarith
      · apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        exact add_le_add_right (pow_le_pow_left₀ (sq_nonneg _)
          (show t^2 ≤ D from le_add_of_nonneg_left (sq_nonneg _)) 2) _

theorem mixed_ratio_large {k z t : ℝ} (hk : 4 ≤ k) (hz : 0 < z) (ht : t ≠ 0) :
    upperDecay k (mixedRatio z t) / z ≤ |t|^(-(k/2)) * density |t|⁻¹ 0 z := by
  let u := mixedRatio z t
  have hu : 0 < u := mixed_ratio_pos hz t
  have ha := abs_pos.mpr ht
  have hm : u ≤ |t|⁻¹ := by
    unfold u mixedRatio
    rw [← one_div,div_le_div_iff₀ (by positivity) ha]
    nlinarith [sq_nonneg (z-|t|),sq_abs t]
  calc
    _ ≤ u^(k/2) / z := div_le_div_of_nonneg_right
      (div_le_self (by positivity : 0 ≤ u^(k/2))
        (one_le_rpow (by linarith : 1 ≤ 1+u) (by linarith : 0 ≤ k-1))) hz.le
    _ = u^(k/2-1) * (u/z) := by
      rw [rpow_sub hu,rpow_one,← mul_div_assoc,div_mul_cancel₀ _ hu.ne']
    _ ≤ (|t|⁻¹)^(k/2-1) * (u/z) :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow hu.le hm (by linarith)) (by positivity)
    _ = _ := by
      rw [Real.inv_rpow ha.le,rpow_sub ha,rpow_one,rpow_neg ha.le,
        mixed_density_scale ha,sq_abs]
      unfold u mixedRatio
      field_simp
      ring

end QuadraticTwists.Hilbert.Hecke
