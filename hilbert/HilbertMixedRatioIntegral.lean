import HilbertMixedRatioBounds

/-! §25. Integrate the two Cauchy bounds with the multiplicative density included. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real

def mixedRadial (k t z : ℝ) := if 0 < z then upperDecay k (mixedRatio z t) / z else 0

theorem mixed_radial_integral {k t : ℝ} (hk : 4 ≤ k) (ht : t ≠ 0) :
    Integrable (mixedRadial k t) ∧
    (∫ z, mixedRadial k t z) ≤ 2 * π * min 1 (|t|^(-(k/2))) := by
  have hp := abs_pos.mpr ht
  have ha := inv_pos.mpr (sq_pos_of_ne_zero ht)
  have hn (z : ℝ) : 0 ≤ mixedRadial k t z := by
    unfold mixedRadial
    split
    · rename_i hz
      have := mixed_ratio_pos hz t
      unfold upperDecay
      positivity
    exact le_rfl
  have h1 (z : ℝ) : mixedRadial k t z ≤ density 1 0 z + density (t^2)⁻¹ 0 z := by
    unfold mixedRadial
    split
    · exact mixed_ratio_small hk ‹_› ht
    unfold density
    positivity
  have h2 (z : ℝ) : mixedRadial k t z ≤ |t|^(-(k/2)) * density |t|⁻¹ 0 z := by
    unfold mixedRadial
    split
    · exact mixed_ratio_large hk ‹_› ht
    unfold density
    positivity
  obtain ⟨a,ea⟩ := cauchy_mass (show (0:ℝ) < 1 by norm_num) 0
  obtain ⟨b,eb⟩ := cauchy_mass ha 0
  obtain ⟨c,ec⟩ := cauchy_mass (inv_pos.mpr hp) 0
  have hi : Integrable (mixedRadial k t) := by
    apply (a.add b).mono'
    · apply Measurable.aestronglyMeasurable
      unfold mixedRadial
      apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
      · unfold upperDecay mixedRatio; fun_prop
      exact measurable_const
    exact Filter.Eventually.of_forall fun z => by rw [norm_of_nonneg (hn z)]; exact h1 z
  refine ⟨hi,?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * π)]
  apply le_min
  · refine (integral_mono hi (a.add b) h1).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add a b,ea,eb]
    ring
  refine (integral_mono hi (c.const_mul _) h2).trans ?_
  rw [integral_const_mul,ec,mul_comm _ π]
  nlinarith [mul_nonneg Real.pi_pos.le (Real.rpow_nonneg hp.le (-(k/2)))]

end QuadraticTwists.Hilbert.Hecke
