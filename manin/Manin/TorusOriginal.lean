import Manin.TorusBounds
import Manin.TorusVariation
import Manin.TorusShrink

/-! Proposition 8.4. Use a fixed ball to bound the integral on the
original orbit. The perturbation of the test may depend on the point. -/
namespace Manin

open MeasureTheory Filter Topology Set

variable {A V Z K : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace Z] [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
    [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Z} [SFinite μ] {F : K × A → V} {R : K × A → ℝ}
    {act : K × A → A} {d : Z → ℝ} {v : Z → V} {x : Z → A}
    {φ : A → ℂ} {ψ : V → ℂ}

noncomputable def torusOriginal (d : Z → ℝ) (v : Z → V) (x : Z → A)
    (φ : A → ℂ) (ψ : V → ℂ) (t : V) (z : Z) : ℂ :=
  (d z : ℂ) * (φ (x z) * ψ (v z - t))

noncomputable def torusPerturbed (d : Z → ℝ) (v : Z → V) (x : Z → A)
    (act : K × A → A) (F : K × A → V) (R : K × A → ℝ)
    (φ : A → ℂ) (ψ : V → ℂ) (t : V) (p : Z × K) : ℂ :=
  (d p.1 : ℂ) * ((R (p.2,x p.1) : ℂ) *
    (φ (act (p.2,x p.1)) * ψ (v p.1 - t + F (p.2,x p.1))))

omit [ProperSpace V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Z]
    [MeasurableSpace K] [TopologicalSpace K] [Monoid K] [CompactSpace A] [TopologicalSpace A] in
theorem torus_variation_weight (hn : ∀ z, 0 ≤ d z) {ε r : ℝ} {k : K}
    (h : ∀ y w, ‖φ y * ψ w - (R (k,y) : ℂ) *
      (φ (act (k,y)) * ψ (w + F (k,y)))‖ ≤ ε ∧
      (r < ‖w‖ → ψ w = 0 ∧ ψ (w + F (k,y)) = 0)) (t : V) (z : Z) :
    ‖torusOriginal d v x φ ψ t z - torusPerturbed d v x act F R φ ψ t (z,k)‖ ≤
      ε * torusBallWeight d v r t z := by
  obtain ⟨he,hz⟩ := h (x z) (v z - t)
  simp only [torusOriginal, torusPerturbed, torusBallWeight]
  by_cases hh : v z - t ∈ Metric.closedBall (0 : V) r
  · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn z),
      indicator_of_mem hh, mul_one, mul_comm ε]
    exact mul_le_mul_of_nonneg_left he (hn z)
  · obtain ⟨h₁,h₂⟩ := hz (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hh)
    simp [indicator_of_not_mem hh,h₁,h₂]

omit [SFinite μ] [ProperSpace V] in
theorem torus_original_bound [MeasurableSpace A] [OpensMeasurableSpace A]
    (hd : Measurable d) (hn : ∀ z, 0 ≤ d z) (hv : Measurable v) (hx : Measurable x)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (hb : ∀ r : ℝ, ∃ M : ℝ, ∀ t, Integrable (torusBallWeight d v r t) μ ∧
      (∫ z, torusBallWeight d v r t z ∂μ) ≤ M) :
    ∃ C : ℝ, ∀ t, Integrable (torusOriginal d v x φ ψ t) μ ∧
      (∫ z, ‖torusOriginal d v x φ ψ t z‖ ∂μ) ≤ C := by
  obtain ⟨a,ha⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨b,hb'⟩ := hk.isCompact.exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨r,hr⟩ := hk.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨M,hM⟩ := hb r
  refine ⟨M * (|a| * |b|), fun t => ?_⟩
  have hm : Measurable (torusOriginal d v x φ ψ t) :=
    hd.complex_ofReal.mul ((hφ.measurable.comp hx).mul
      (hψ.measurable.comp ((continuous_id.sub continuous_const).measurable.comp hv)))
  have hmj (z : Z) : ‖torusOriginal d v x φ ψ t z‖ ≤
      torusBallWeight d v r t z * (|a| * |b|) := by
    by_cases hz : ψ (v z - t) = 0
    · simp only [torusOriginal,hz,mul_zero,norm_zero]
      exact mul_nonneg (torusBallWeight_nonneg hn r t z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hs : v z - t ∈ tsupport ψ := subset_closure hz
    have hw : v z - t ∈ Metric.closedBall (0 : V) r := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hr _ hs
    rw [torusOriginal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn z),
      norm_mul, torusBallWeight, indicator_of_mem hw, mul_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((ha _ (mem_univ _)).trans (le_abs_self _))
      ((hb' _ hs).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)) (hn z)
  have hi := (hM t).1.mul_const (|a| * |b|)
  have ht := hi.mono' hm.aestronglyMeasurable (Eventually.of_forall hmj)
  refine ⟨ht,(integral_mono ht.norm hi hmj).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hM t).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end Manin
