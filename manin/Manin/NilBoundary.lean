import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma

/-! §6. Continuous approximation of tests with exceptional set on a
closed null boundary. The continuous error bound holds at every point,
including the boundary where values of the original test are arbitrary. -/

namespace Manin

open MeasureTheory Filter Set Topology

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    {ω : Measure A} [IsFiniteMeasure ω] {Z : Set A} {f : A → ℂ}

/-- The function need not be measurable on the boundary. -/
theorem integrable_nil_boundary (hZ : IsClosed Z) (hz : ω Z = 0)
    (hf : ContinuousOn f Zᶜ) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) : Integrable f ω := by
  obtain ⟨C, hC⟩ := hb
  have ha : ∀ᵐ x ∂ω, x ∈ Zᶜ := by
    rw [ae_iff]
    simpa using hz
  have hm := hf.aestronglyMeasurable (μ := ω) hZ.isOpen_compl.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem ha] at hm
  exact (integrable_const C).mono' hm (Eventually.of_forall hC)

variable [CompactSpace A] [T2Space A] [ω.OuterRegular]

/-- Cut the test off on an open neighborhood of Z. The same cutoff
times a fixed bound majorizes the error with arbitrarily small integral. -/
theorem nil_boundary_approx (hZ : IsClosed Z) (hz : ω Z = 0)
    (hf : ContinuousOn f Zᶜ) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ g c : A → ℂ, Continuous g ∧ Continuous c ∧
      (∀ x, ‖f x - g x‖ ≤ (c x).re) ∧ (∀ x, (c x).im = 0) ∧ ‖∫ x, c x ∂ω‖ < ε := by
  obtain ⟨C, hC⟩ := hb
  let M := |C| + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hb' (x : A) : ‖f x‖ ≤ M := ((hC x).trans (le_abs_self _)).trans (lt_add_one _).le
  obtain ⟨U, hZU, ho, hU⟩ := Z.exists_isOpen_lt_of_lt (μ := ω) (ENNReal.ofReal (ε / M))
    (by rw [hz]; exact ENNReal.ofReal_pos.mpr (div_pos hε hM))
  obtain ⟨V, hV, hZV, hVU⟩ := normal_exists_closure_subset hZ ho hZU
  obtain ⟨ρ, h₀, h₁, hρ⟩ := exists_continuous_zero_one_of_isClosed
    ho.isClosed_compl isClosed_closure (disjoint_compl_left_iff.mpr hVU)
  let g := fun x => f x - (ρ x : ℂ) * f x
  let c := fun x => ((ρ x * M : ℝ) : ℂ)
  refine ⟨g, c, ?_, Complex.continuous_ofReal.comp (ρ.continuous.mul continuous_const),
    ?_, fun _ => Complex.ofReal_im _, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ Z
    · refine (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds (hZV hx)] with y hy
      simp [g, show ρ y = 1 from h₁ (subset_closure hy)]
    · have hfx : ContinuousAt f x := hf.continuousAt (hZ.isOpen_compl.mem_nhds hx)
      have hr : Continuous (fun y => (ρ y : ℂ)) := Complex.continuous_ofReal.comp ρ.continuous
      exact hfx.sub (hr.continuousAt.mul hfx)
  · intro x
    unfold g c
    rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ x).1,
      Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (hb' x) (hρ x).1
  · have hs (x : A) (hx : x ∉ U) : c x = 0 := by
      simp [c, show ρ x = 0 from h₀ hx]
    have hnorm (x : A) (_ : x ∈ U) : ‖c x‖ ≤ M := by
      unfold c
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hρ x).1 hM.le)]
      exact mul_le_of_le_one_left hM.le (hρ x).2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    refine (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top ω U)
      ((ae_restrict_mem ho.measurableSet).mono hnorm)).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp (ENNReal.toReal_lt_of_lt_ofReal hU)

end Manin
