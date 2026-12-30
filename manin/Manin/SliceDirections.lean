import Manin.Slice
import Mathlib.Analysis.Convex.Measure

/-! §4, pp. 30–31. Work in the chart used for the transverse integral.
Fixing the last coordinate at one gives a convex set of directions whose
ordinary interior in W maps into the interior of the entire dual cone. -/

namespace Manin

open MeasureTheory Filter Set Topology

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The dual cone of the set of effective classes. -/
def dualRegion (C : Set E) : Set (E →L[ℝ] ℝ) := {t | ∀ y ∈ C, 0 ≤ t y}

/-- Transverse coordinates of the height-one slice of the dual cone. -/
def sliceDirections (e : (E →L[ℝ] ℝ) ≃L[ℝ] (W × ℝ)) (C : Set E) : Set W :=
  (fun v => e.symm (v,1)) ⁻¹' dualRegion C

theorem isClosed_sliceDirections (e : (E →L[ℝ] ℝ) ≃L[ℝ] (W × ℝ)) (C : Set E) :
    IsClosed (sliceDirections e C) := by
  have h : IsClosed (dualRegion C) := by
    simp only [dualRegion, Set.setOf_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ y).continuous
  exact h.preimage (e.symm.continuous.comp (continuous_id.prodMk continuous_const))

theorem convex_sliceDirections (e : (E →L[ℝ] ℝ) ≃L[ℝ] (W × ℝ)) (C : Set E) :
    Convex ℝ (sliceDirections e C) := by
  intro u hu v hv a b ha hb hab y hy
  have heq : (a • u + b • v, (1 : ℝ)) = a • (u, (1 : ℝ)) + b • (v, (1 : ℝ)) := by
    exact Prod.ext rfl (by simpa using hab.symm)
  change 0 ≤ e.symm (a • u + b • v, 1) y
  rw [heq, map_add, map_smul, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hu y hy)) (mul_nonneg hb (hv y hy))

/-- Thus the two pointwise cases in the proof of (4.8) exhaust almost
every transverse direction. This includes zero-dimensional W. -/
theorem frontier_sliceDirections_null [MeasurableSpace W] [BorelSpace W]
    [FiniteDimensional ℝ W] (e : (E →L[ℝ] ℝ) ≃L[ℝ] (W × ℝ)) (C : Set E)
    (ν : Measure W) [ν.IsAddHaarMeasure] : ν (frontier (sliceDirections e C)) = 0 :=
  (convex_sliceDirections e C).addHaar_frontier ν

/-- Near a height-one point, divide by the positive last coordinate to
return to the slice. Positive rescaling preserves all dual inequalities. -/
theorem interior_dualRegion_of_slice (e : (E →L[ℝ] ℝ) ≃L[ℝ] (W × ℝ))
    {C : Set E} {v : W} (hv : v ∈ interior (sliceDirections e C)) :
    e.symm (v,1) ∈ interior (dualRegion C) := by
  let t := e.symm (v,1)
  let p := fun w : E →L[ℝ] ℝ => (e w).2⁻¹ • (e w).1
  have ht : e t = (v,1) := e.apply_symm_apply _
  have hpos : 0 < (e t).2 := by simp [ht]
  have hp : ContinuousAt p t :=
    (e.continuous.snd.continuousAt.inv₀ hpos.ne').smul e.continuous.fst.continuousAt
  have hpv : p t = v := by simp [p, ht]
  have hslice : ∀ᶠ w in 𝓝 t, p w ∈ sliceDirections e C :=
    hp.preimage_mem_nhds (by rw [hpv]; exact mem_interior_iff_mem_nhds.mp hv)
  have hheight : ∀ᶠ w in 𝓝 t, 0 < (e w).2 :=
    (e.continuous.snd.tendsto t).eventually (lt_mem_nhds hpos)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hslice, hheight] with w hw h
  have heq : (e w).2 • e.symm (p w, 1) = w := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply]
    exact Prod.ext (smul_inv_smul₀ h.ne' _) (by simp)
  intro y hy
  have hpair : 0 ≤ e.symm (p w,1) y := hw y hy
  calc
    0 ≤ ((e w).2 • e.symm (p w,1)) y := by
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg h.le hpair
    _ = w y := congrArg (fun u : E →L[ℝ] ℝ => u y) heq

end Manin
