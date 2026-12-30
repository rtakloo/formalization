import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! §4, p. 30 of arXiv:2612.37749v1. For a fixed splitting of the
height coordinate, Lebesgue measure on that coordinate determines a
unique transverse factor. The input dt must still be identified with
the lattice-normalized measure of the paper. -/

namespace Manin

open MeasureTheory
open scoped ENNReal

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Absorb the full Haar scalar into the transverse coordinate. This also
determines the mass of the point when the transverse space is zero. -/
theorem exists_transverse_haar (dt : Measure V) [dt.IsAddHaarMeasure]
    (e : V ≃L[ℝ] W × ℝ) :
    ∃ ν : Measure W, ν.IsAddHaarMeasure ∧ dt.map e = ν.prod volume := by
  let m : Measure W := Measure.addHaar
  let c : ℝ≥0∞ := Measure.addHaarScalarFactor (dt.map e) (m.prod (volume : Measure ℝ))
  have hpos : c ≠ 0 := by
    simpa only [c, ne_eq, ENNReal.coe_eq_zero] using
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
        (dt.map e) (m.prod (volume : Measure ℝ))).ne'
  refine ⟨c • m, Measure.IsAddHaarMeasure.smul m hpos ENNReal.coe_ne_top, ?_⟩
  have h : dt.map e = c • m.prod (volume : Measure ℝ) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  rw [h]
  ext s hs
  rw [Measure.smul_apply, Measure.prod_apply hs, Measure.prod_apply hs, lintegral_smul_measure]

omit [BorelSpace W] [FiniteDimensional ℝ W] [BorelSpace V] in
/-- Evaluate on a cylinder of longitudinal length one to recover the first factor. -/
theorem transverse_haar_unique {dt : Measure V} {e : V ≃L[ℝ] W × ℝ}
    {ν ν' : Measure W} (h : dt.map e = ν.prod volume) (h' : dt.map e = ν'.prod volume) :
    ν = ν' := by
  ext s _
  have he := congrArg (fun m : Measure (W × ℝ) => m (s ×ˢ Set.Icc (0 : ℝ) 1)) (h.symm.trans h')
  simpa [Measure.prod_prod, Real.volume_Icc] using he

end Manin
