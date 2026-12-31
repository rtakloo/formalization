import Manin.TorusMajorant
import Manin.TorusEnlarge
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Proposition 8.4. Compare the unsmoothed mass of a translated ball
with a single smoothed integral on an enlarged window. -/
namespace Manin

open MeasureTheory Filter Topology Set

variable {A V Z K : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace Z] [TopologicalSpace K] [One K] [MeasurableSpace K]
    [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure Z} [SFinite μ] {F : K × A → V} {R : K × A → ℝ}
    {d : Z → ℝ} {v : Z → V} {x : Z → A}

noncomputable def torusBallWeight (d : Z → ℝ) (v : Z → V) (r : ℝ) (t : V) (z : Z) : ℝ :=
  d z * (Metric.closedBall (0 : V) r).indicator (fun _ => (1 : ℝ)) (v z - t)

noncomputable def torusMovingWeight (d : Z → ℝ) (v : Z → V) (x : Z → A)
    (F : K × A → V) (R : K × A → ℝ) (b : V → ℝ) (t : V) (p : Z × K) : ℝ :=
  d p.1 * (R (p.2,x p.1) * b (v p.1 - t + F (p.2,x p.1)))

omit [ProperSpace V] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Z] in
theorem torusBallWeight_nonneg (hn : ∀ z, 0 ≤ d z) (r : ℝ) (t : V) (z : Z) :
    0 ≤ torusBallWeight d v r t z :=
  mul_nonneg (hn z) (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem torus_ball_bound (hF : Continuous F) (hF1 : ∀ y, F (1,y) = 0)
    (hR : Continuous R) (hR1 : ∀ y, R (1,y) = 1) (hn : ∀ p, 0 ≤ R p)
    (hd : Measurable d) (hdn : ∀ z, 0 ≤ d z) (hv : Measurable v)
    (hb : ∀ b : V → ℝ, Continuous b → HasCompactSupport b → (∀ w, 0 ≤ b w) →
      ∀ U ∈ 𝓝 (1 : K), ∃ (κ : Measure K) (M : ℝ), IsProbabilityMeasure κ ∧
        (∀ᵐ k ∂κ, k ∈ U) ∧ ∀ t, Integrable (torusMovingWeight d v x F R b t) (μ.prod κ) ∧
          (∫ p, torusMovingWeight d v x F R b t p ∂μ.prod κ) ≤ M)
    (r : ℝ) :
    ∃ M : ℝ, ∀ t, Integrable (torusBallWeight d v r t) μ ∧
      (∫ z, torusBallWeight d v r t z ∂μ) ≤ M := by
  obtain ⟨b,hc,hk,hpos,he⟩ := torus_enlarge hF hF1 hR hR1 hn r
  obtain ⟨κ,M,hκ,hu,hM⟩ := hb b hc hk hpos _ he
  letI : IsProbabilityMeasure κ := hκ
  have ha (t : V) : Measurable (torusBallWeight d v r t) :=
    hd.mul ((measurable_const.indicator measurableSet_closedBall).comp
      ((continuous_id.sub continuous_const).measurable.comp hv))
  have hm := torus_majorant (C := 2) (by norm_num) ha hM (by
    intro t
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hu] with p hp
    rw [Real.norm_of_nonneg (torusBallWeight_nonneg hdn r t p.1)]
    unfold torusBallWeight torusMovingWeight
    rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hp (x p.1) (v p.1 - t)) (hdn p.1))
  refine ⟨2 * M, fun t => ⟨(hm t).1,?_⟩⟩
  exact (integral_mono (hm t).1 (hm t).1.norm (fun z => le_abs_self _)).trans (hm t).2

end Manin
