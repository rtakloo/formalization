import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! §4, p. 30. The joint test after changing the height metric. Translation
invariance of dt removes the shift in the inner integral. The outer
exponential enters the density of the new adelic measure. -/

namespace Manin

open MeasureTheory Filter Set

variable {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The smooth metric sees a joint test, with shift depending on the adelic variable. -/
noncomputable def metricTest (κ : V →L[ℝ] ℝ) (m : A → V) (φ : A → ℂ) (ψ : V → ℂ)
    (z : A × V) : ℂ :=
  φ z.1 * (Real.exp (-κ (m z.1)) : ℂ) * ψ (z.2 + m z.1)

variable [TopologicalSpace A] {m : A → V}

theorem continuous_metricTest (κ : V →L[ℝ] ℝ) (hm : Continuous m)
    {φ : A → ℂ} {ψ : V → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    Continuous (metricTest κ m φ ψ) := by
  unfold metricTest
  fun_prop

/-- One compact set contains the supports of all the shifted Picard tests. -/
theorem metricTest_support [CompactSpace A] (κ : V →L[ℝ] ℝ) (hm : Continuous m)
    (φ : A → ℂ) {ψ : V → ℂ} (hc : HasCompactSupport ψ) :
    ∃ K : Set V, IsCompact K ∧ ∀ a v, v ∉ K → metricTest κ m φ ψ (a,v) = 0 := by
  have h : Continuous (fun z : V × A => z.1 - m z.2) :=
    continuous_fst.sub (hm.comp continuous_snd)
  have hK := (show IsCompact (tsupport ψ) from hc).prod (isCompact_univ (X := A))
  refine ⟨_, hK.image h, fun a v hv => ?_⟩
  have he : ψ (v + m a) = 0 := by
    by_contra hn
    exact hv ⟨(v + m a, a), ⟨subset_closure hn, mem_univ _⟩, add_sub_cancel_right _ _⟩
  simp [metricTest, he]

variable [MeasurableSpace A] [OpensMeasurableSpace A]
    [MeasurableSpace V] [BorelSpace V] {ω ω' : Measure A}

/-- Compute the iterated integral. The density identity is a geometric
hypothesis on the two metrics, and translation of the inner variable
introduces no extra factor. -/
theorem integral_metricTest (κ : V →L[ℝ] ℝ) (hm : Continuous m)
    (hω : ω' = ω.withDensity (fun a => ENNReal.ofReal (Real.exp (-κ (m a)))))
    (φ : A → ℂ) (ψ : V → ℂ) (dt : Measure V) [dt.IsAddHaarMeasure] :
    (∫ a, (∫ v, metricTest κ m φ ψ (a,v) ∂dt) ∂ω) =
      (∫ a, φ a ∂ω') * (∫ v, ψ v ∂dt) := by
  have hd : Measurable (fun a => ENNReal.ofReal (Real.exp (-κ (m a)))) :=
    (Real.continuous_exp.comp (κ.continuous.comp hm).neg).measurable.ennreal_ofReal
  have hi (a : A) : (∫ v, metricTest κ m φ ψ (a,v) ∂dt) =
      (φ a * (Real.exp (-κ (m a)) : ℂ)) * (∫ v, ψ v ∂dt) := by
    simp only [metricTest]
    rw [integral_const_mul, integral_add_right_eq_self ψ]
  simp_rw [hi]
  rw [integral_mul_const, hω,
    integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine congrArg (fun c : ℂ => c * (∫ v, ψ v ∂dt)) (integral_congr_ae ?_)
  filter_upwards with a
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, mul_comm]

end Manin
