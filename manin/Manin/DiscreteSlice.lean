import Manin.Products
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! §4, (4.8). The normalized measure on triples of adelic point, scaled
multiheight and log-height displacement. Its restriction to any upper
displacement cutoff is a finite sum, even if several atoms coincide. -/

namespace Manin

open MeasureTheory Set

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V] [SMul ℝ V]
  (D : CountingData P A V)

noncomputable def discreteSliceAtom (B : ℝ) (x : P) : Measure (A × V × ℝ) :=
  ENNReal.ofReal ((D.height x)⁻¹ / Real.log B ^ (D.b - 1)) •
    Measure.dirac (D.adelic x, (Real.log B)⁻¹ • D.multiheight x, Real.log (D.height x) - Real.log B)

noncomputable def discreteSlice (B : ℝ) : Measure (A × V × ℝ) :=
  Measure.sum (discreteSliceAtom D B)

theorem restrict_discreteSlice {B : ℝ} (hB : 1 < B) (R : ℝ) :
    (discreteSlice D B).restrict {p | p.2.2 ≤ R} =
      ∑ x ∈ D.window (B * Real.exp R), discreteSliceAtom D B x := by
  classical
  have hm : MeasurableSet {p : A × V × ℝ | p.2.2 ≤ R} :=
    measurableSet_le measurable_snd.snd measurable_const
  ext s hs
  rw [Measure.restrict_apply hs, discreteSlice, Measure.sum_apply _ (hs.inter hm),
    Measure.finset_sum_apply, tsum_eq_sum (s := D.window (B * Real.exp R))]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [mem_exp_window_iff D hB] at hx
    simp [discreteSliceAtom, Measure.smul_apply, Measure.dirac_apply' _ (hs.inter hm),
      Measure.dirac_apply' _ hs, Set.indicator, hx]
  · intro x hx
    rw [mem_exp_window_iff D hB] at hx
    simp [discreteSliceAtom, Measure.smul_apply, Measure.dirac_apply' _ (hs.inter hm),
      Set.indicator, hx]

theorem isFiniteMeasure_restrict_discreteSlice {B : ℝ} (hB : 1 < B) (R : ℝ) :
    IsFiniteMeasure ((discreteSlice D B).restrict {p | p.2.2 ≤ R}) := by
  rw [restrict_discreteSlice D hB]
  haveI : ∀ x, IsFiniteMeasure (discreteSliceAtom D B x) := fun x =>
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

theorem isFiniteMeasureOnCompacts_discreteSlice [TopologicalSpace A] [TopologicalSpace V]
    {B : ℝ} (hB : 1 < B) : IsFiniteMeasureOnCompacts (discreteSlice D B) := by
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := (hK.image continuous_snd.snd).bddAbove
  haveI := isFiniteMeasure_restrict_discreteSlice D hB R
  have h : K ⊆ {p : A × V × ℝ | p.2.2 ≤ R} := fun p hp => hR (mem_image_of_mem _ hp)
  exact (measure_mono h).trans_lt (by rw [← Measure.restrict_apply_univ]; exact measure_lt_top _ _)

theorem integral_discreteSlice [MeasurableSingletonClass A] [MeasurableSingletonClass V]
    (φ : A → ℂ) (ψ : V → ℂ) {q : ℝ → ℝ} {R B : ℝ}
    (hB : 1 < B) (hR : ∀ z, R < z → q z = 0) :
    (∫ p : A × V × ℝ, φ p.1 * ψ p.2.1 * (q p.2.2 : ℂ) ∂discreteSlice D B) =
      productSum D φ ψ q R B := by
  have hz : ∀ p : A × V × ℝ, p ∉ {p : A × V × ℝ | p.2.2 ≤ R} →
      φ p.1 * ψ p.2.1 * (q p.2.2 : ℂ) = 0 := by
    intro p hp
    simp [hR _ (not_le.mp hp)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, restrict_discreteSlice D hB,
    integral_finset_sum_measure, productSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hw : 0 ≤ (D.height x)⁻¹ / Real.log B ^ (D.b - 1) :=
      div_nonneg (inv_nonneg.mpr (D.height_pos x).le) (pow_nonneg (Real.log_pos hB).le _)
    rw [discreteSliceAtom, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_div]
    simp only [div_eq_mul_inv]
    ring
  · exact fun _ _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top

end Manin
