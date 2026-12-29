import HilbertMixedLarge
import HilbertBallCharacters

/-! §25. The allowable additive variables in each regular torus
shell have volume at most q^r, also for scalar valuations above r. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μ" => localHaar w.maximalIdeal

def mixedBall (t : K) (r j : ℕ) : Set K :=
  {b : K | ‖t‖ ≤ q^((r:ℝ)-j) ∧ ‖b‖ ≤ q^j ∧ ‖b*t+1‖ ≤ q^((r:ℝ)-j)}

theorem mixed_ball_measurable (t : K) (r j : ℕ) : MeasurableSet (mixedBall w t r j) := by
  unfold mixedBall
  simp only [Set.setOf_and]
  exact ((isClosed_le continuous_const continuous_const).inter
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const))).measurableSet

theorem mixed_translated_volume (x : K) (i : ℕ) :
    (μ) (Metric.closedBall x (q^i)) = ENNReal.ofReal (q^i) := by
  have he : Metric.closedBall x (q^i) =
      (fun b : K => b + -x) ⁻¹' Metric.closedBall (0:K) (q^i) := by
    ext b
    simp only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right,dist_eq_norm,sub_eq_add_neg,neg_zero,add_zero]
  rw [he,measure_preimage_add_right,← ofReal_measureReal (isCompact_closedBall _ _).measure_ne_top,
    large_radius]

theorem mixed_ball_volume (t : K) (r j : ℕ) :
    (μ) (mixedBall w t r j) ≤ ENNReal.ofReal (q^r) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  by_cases hj : j ≤ r
  · rw [← mixed_translated_volume w 0 r]
    apply measure_mono
    rintro b ⟨_,hb,_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb.trans (pow_le_pow_right₀ hq.le hj)
  rw [← mixed_translated_volume w (-t⁻¹) r]
  apply measure_mono
  rintro b ⟨ht,hb,hu⟩
  obtain ⟨e,_,he,_,hm⟩ := mixed_large_range w b t r j (lt_of_not_ge hj) ht hb hu
  exact Metric.closedBall_subset_closedBall (pow_le_pow_right₀ hq.le (by omega : e+r-j ≤ r)) hm

end QuadraticTwists.Hilbert.Hecke
