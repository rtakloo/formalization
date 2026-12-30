import Manin.Counting
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! End of §4 (p. 32). First use the test limit with the measure restricted
to the Brauer set. The closure equality is a consequence of that limit.
Reciprocity, the arithmetic data and positivity of α and β remain inputs. -/

namespace Manin

open Filter Topology MeasureTheory Set

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [TopologicalSpace A] {D : CountingData P A V}

/-- Every neighborhood of each point of S has positive restricted mass. -/
def PositiveOn (μ : Measure A) (S : Set A) : Prop :=
  ∀ a ∈ S, ∀ U : Set A, IsOpen U → a ∈ U → 0 < μ U

/-- Full support of the ambient measure passes to restriction on an open set. -/
theorem positiveOn_restrict [OpensMeasurableSpace A] (μ : Measure A)
    [Measure.IsOpenPosMeasure μ] {S : Set A} (ho : IsOpen S) :
    PositiveOn (μ.restrict S) S := by
  intro a ha U hU hu
  rw [Measure.restrict_apply hU.measurableSet]
  exact (hU.inter ho).measure_pos μ ⟨a, hu, ha⟩

theorem theta_pos_of_positiveOn [Nonempty P] {S : Set A}
    (hin : range D.adelic ⊆ S) (hs : PositiveOn D.omega S)
    (ha : 0 < D.alpha) (hb : 0 < D.beta) : 0 < D.alpha * D.beta * D.tau := by
  letI := D.omega_finite
  obtain ⟨x⟩ := ‹Nonempty P›
  have h := hs (D.adelic x) (hin ⟨x, rfl⟩) univ isOpen_univ (mem_univ _)
  exact mul_pos (mul_pos ha hb) (ENNReal.toReal_pos h.ne' (measure_ne_top _ _))

variable [TopologicalSpace V] [SMul ℝ V]

/-- A test vanishing at all rational points must have zero integral. -/
theorem integral_zero_of_formula5 (h5 : Formula5 D) (ha : 0 < D.alpha)
    (hb : 0 < D.beta) {f : A → ℝ} (hf : Continuous f)
    (hz : ∀ x, f (D.adelic x) = 0) : (∫ a, f a ∂D.omega) = 0 := by
  have h := h5 (fun a => (f a : ℂ)) (fun _ => 1)
    (Complex.continuous_ofReal.comp hf) continuous_const
  simp only [hz, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_div,
    integral_complex_ofReal, integral_const, Complex.real_smul, mul_one] at h
  have heq := tendsto_nhds_unique h (tendsto_const_nhds (x := (0 : ℂ)))
  have ha' : D.sigma.real univ ≠ 0 := ha.ne'
  simpa [mul_eq_zero, hb.ne', ha'] using heq

variable [CompactSpace A] [T2Space A] [OpensMeasurableSpace A]

/-- An omitted point in S would yield a separating test of positive mass. -/
theorem subset_closure_of_formula5 {S : Set A} (h5 : Formula5 D)
    (ha : 0 < D.alpha) (hb : 0 < D.beta) (hs : PositiveOn D.omega S) :
    S ⊆ closure (range D.adelic) := by
  letI := D.omega_finite
  intro a haS
  by_contra h
  obtain ⟨f, hone, hzero, hc, hr⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := a)) isClosed_closure (Set.disjoint_singleton_left.mpr h)
  have hfa : f a = 1 := hone (mem_singleton a)
  have hpos : 0 < ∫ x, f x ∂D.omega :=
    (integral_pos_iff_support_of_nonneg (fun x => (hr x).1)
      (f.continuous.integrable_of_hasCompactSupport hc)).mpr
      (hs a haS _ f.continuous.isOpen_support (show f a ≠ 0 by simp [hfa]))
  exact hpos.ne' (integral_zero_of_formula5 h5 ha hb f.continuous
    (fun x => hzero (subset_closure ⟨x, rfl⟩)))

/-- In the application, R is the image of X(F) and S the Brauer set.
Only inclusion of rational points in S and closedness of S are used here. -/
theorem closures_of_formula5 {R S : Set A} (h5 : Formula5 D)
    (ha : 0 < D.alpha) (hb : 0 < D.beta) (hs : PositiveOn D.omega S)
    (hu : range D.adelic ⊆ R) (hr : R ⊆ S) (hc : IsClosed S) :
    closure (range D.adelic) = closure R ∧ closure R = S := by
  have h := subset_closure_of_formula5 h5 ha hb hs
  have hRS := closure_minimal hr hc
  exact ⟨(closure_mono hu).antisymm (hRS.trans h),
    hRS.antisymm (h.trans (closure_mono hu))⟩

/-- Finish the argument on p. 32 with the Brauer-restricted measure.
The same measure is now identified as the restriction to the closure of R.
The nonemptiness of P supplies a point of S for the positivity argument. -/
theorem count_and_closure_of_formula5 [Nonempty P] {R S : Set A}
    {ω : Measure A} [Measure.IsOpenPosMeasure ω] (hω : D.omega = ω.restrict S)
    (h5 : Formula5 D) (ha : 0 < D.alpha) (hb : 0 < D.beta)
    (hu : range D.adelic ⊆ R) (hr : R ⊆ S) (hc : IsClosed S) (ho : IsOpen S) :
    closure (range D.adelic) = closure R ∧ closure R = S ∧
    D.omega = ω.restrict (closure R) ∧ 0 < D.alpha * D.beta * D.tau ∧
    Asymptotics.IsEquivalent atTop (fun B : ℝ => ((D.window B).card : ℝ))
      (fun B => D.alpha * D.beta * D.tau * scale D.b B) := by
  have hs : PositiveOn D.omega S := hω.symm ▸ positiveOn_restrict ω ho
  obtain ⟨hU, hR⟩ := closures_of_formula5 h5 ha hb hs hu hr hc
  have hθ := theta_pos_of_positiveOn (hu.trans hr) hs ha hb
  exact ⟨hU, hR, by rw [hR, hω], hθ, count_asymptotic_of_formula5 h5 hθ⟩

end Manin
