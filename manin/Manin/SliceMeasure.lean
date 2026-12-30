import Manin.ConeControl
import Manin.SliceDirections

/-! §4, pp. 30–31. The chart description of the quotient measure yields
the slice support used to remove compact support restrictions in (5). -/

namespace Manin

open MeasureTheory Filter

variable {P A E W : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]

/-- Push the restricted measure from transverse directions onto the slice.
The normalization of the quotient measure is a separate input. -/
theorem sliceSupport_of_map (e : (E →L[ℝ] ℝ) ≃L[ℝ] (W × ℝ)) {C : Set E} {a : E}
    {D : CountingData P A (E →L[ℝ] ℝ)} {ν : Measure W} (he : ∀ t, (e t).2 = t a)
    (hσ : D.sigma = (ν.restrict (sliceDirections e C)).map (fun v => e.symm (v,1))) :
    SliceSupport D C a := by
  have hm : Continuous (fun v : W => e.symm (v, (1 : ℝ))) :=
    e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  rw [SliceSupport, hσ]
  apply (ae_map_iff (p := fun t => t ∈ dualSlice C a) hm.measurable.aemeasurable
    (isClosed_dualSlice C a).measurableSet).mpr
  filter_upwards [ae_restrict_mem (μ := ν) (isClosed_sliceDirections e C).measurableSet] with v hv
  refine ⟨hv, ?_⟩
  change e.symm (v,1) a = 1
  rw [← he, e.apply_symm_apply]

end Manin
