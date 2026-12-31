import Manin.SmallBumps
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Corollary 6.4, final compactness argument. The weak limit is supplied
by unfolding and the equicontinuity by the enlarged box estimate. -/

namespace Manin

open MeasureTheory Filter Topology

variable {ι X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {π : Measure X} [IsFiniteMeasure π] [π.IsOpenPosMeasure]
    {F : ι → C(X, ℂ)} {l : Filter ι} {c : ℂ}
    (heq : Equicontinuous (fun i x => F i x))
    (hw : ∀ K : C(X, ℂ), Tendsto (fun i => ∫ x, K x * F i x ∂π) l
      (𝓝 (c * ∫ x, K x ∂π)))

include hw

/-- One normalized test near x suffices for each prescribed tolerance. -/
theorem nil_pointwise_of_weak (x : X) (hx : EquicontinuousAt (fun i y => F i y) x) :
    Tendsto (fun i => F i x) l (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hhalf := half_pos hε
  let U := {y : X | ∀ i, dist (F i x) (F i y) < ε / 2}
  have hU : U ∈ 𝓝 x := Metric.equicontinuousAt_iff_right.mp hx _ hhalf
  obtain ⟨k, hk, _, hn, hs, hi⟩ := exists_normalized_bump π x hU
  letI : IsProbabilityMeasure (bumpMeasure π k) :=
    isProbabilityMeasure_bumpMeasure hk hn hi
  have ht : Tendsto (fun i => ∫ y, F i y ∂bumpMeasure π k) l (𝓝 c) := by
    have h := hw ⟨fun y => (k y : ℂ), Complex.continuous_ofReal.comp hk⟩
    simp only [ContinuousMap.coe_mk, integral_complex_ofReal, hi, Complex.ofReal_one, mul_one] at h
    simp_rw [integral_bumpMeasure hk hn, Complex.real_smul]
    exact h
  filter_upwards [Metric.tendsto_nhds.mp ht _ hhalf] with i hdist
  have hb : ∀ᵐ y ∂bumpMeasure π k, ‖F i x - F i y‖ ≤ ε / 2 := by
    filter_upwards [ae_mem_tsupport_bumpMeasure hk] with y hy
    rw [← dist_eq_norm]
    exact (hs hy i).le
  have hnear : dist (F i x) (∫ y, F i y ∂bumpMeasure π k) ≤ ε / 2 := by
    have hfi : Integrable (F i) (bumpMeasure π k) :=
      (F i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h := norm_integral_le_of_norm_le_const (f := fun y => F i x - F i y) hb
    rw [integral_sub (integrable_const _) hfi] at h
    rw [dist_eq_norm]
    simpa using h
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hnear hdist).trans_eq
    (add_halves ε))

include heq

/-- On the compact quotient equicontinuity upgrades the pointwise result
to uniform convergence even when the translation filter is not sequential. -/
theorem nil_uniform_of_weak :
    TendstoUniformly (fun i x => F i x) (fun _ => c) l := by
  have hp : Tendsto (fun i x => F i x) l (𝓝 fun _ => c) :=
    tendsto_pi_nhds.mpr fun x => nil_pointwise_of_weak hw x (heq x)
  exact UniformFun.tendsto_iff_tendstoUniformly.mp
    ((heq.tendsto_uniformFun_iff_pi l (fun _ => c)).mpr hp)

theorem nil_continuousMap_of_weak :
    Tendsto F l (𝓝 (ContinuousMap.const X c)) := by
  refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K _ => ?_
  exact (nil_uniform_of_weak heq hw).tendstoUniformlyOn

end Manin
