import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! §4, pp. 28–29. The marginal in (4.4) and the lattice factor in
(4.5). The coordinate measure is i times the push-forward of dt. -/

namespace Manin

open MeasureTheory Set

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace Z] (e : V ≃L[ℝ] W × Z) {g : V → ℝ}

/-- Integrate out the character coordinates in the chosen height chart. -/
noncomputable def heightMarginal (da : Measure Z) (g : V → ℝ) (w : W) : ℝ :=
  ∫ z, g (e.symm (w,z)) ∂da

/-- The compact projection of the support to Z controls all the integrals. -/
theorem continuous_heightMarginal [BorelSpace Z] (da : Measure Z)
    [IsFiniteMeasureOnCompacts da] (hg : Continuous g) (hc : HasCompactSupport g) :
    Continuous (heightMarginal e da g) := by
  have hk : IsCompact (tsupport (g ∘ e.symm)) := hc.comp_homeomorph e.symm.toHomeomorph
  rw [continuous_iff_continuousOn_univ]
  unfold heightMarginal
  apply continuousOn_integral_of_compact_support (hk.image continuous_snd)
  · exact (hg.comp e.symm.continuous).continuousOn
  · intro w z _ hz
    by_contra h
    exact hz ⟨(w,z), subset_closure h, rfl⟩

/-- The compact projection to W contains the support of the marginal. -/
theorem compact_heightMarginal (da : Measure Z) (hc : HasCompactSupport g) :
    HasCompactSupport (heightMarginal e da g) := by
  have hk : IsCompact (tsupport (g ∘ e.symm)) := hc.comp_homeomorph e.symm.toHomeomorph
  refine exists_compact_iff_hasCompactSupport.mp ⟨_, hk.image continuous_fst, ?_⟩
  intro w hw
  have hz (z : Z) : g (e.symm (w,z)) = 0 := by
    by_contra h
    exact hw ⟨(w,z), subset_closure h, rfl⟩
  simp [heightMarginal, hz]

/-- Fubini and the coordinate normalization in §1 supply exactly the factor
which cancels the denominator i in (4.4). -/
theorem integral_heightMarginal [MeasurableSpace W] [BorelSpace W] [BorelSpace Z]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]
    {dw : Measure W} [dw.IsAddHaarMeasure] {da : Measure Z} [da.IsAddHaarMeasure]
    {dt : Measure V} {i : ℝ} (hi : 0 < i)
    (hdt : dt.map e = (ENNReal.ofReal i)⁻¹ • dw.prod da)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    (∫ w, heightMarginal e da g w ∂dw) = i * (∫ v, g v ∂dt) := by
  have hp : Continuous (fun p : W × Z => g (e.symm p)) := hg.comp e.symm.continuous
  have hint : Integrable (fun p : W × Z => g (e.symm p)) (dw.prod da) :=
    hp.integrable_of_hasCompactSupport (hc.comp_homeomorph e.symm.toHomeomorph)
  have hmap : (∫ v, g v ∂dt) = ∫ p, g (e.symm p) ∂dt.map e := by
    rw [integral_map_of_stronglyMeasurable e.continuous.measurable hp.stronglyMeasurable]
    simp only [e.symm_apply_apply]
  rw [hmap, hdt, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hi.le,
    smul_eq_mul, mul_inv_cancel_left₀ hi.ne', integral_prod _ hint]
  rfl

end Manin
