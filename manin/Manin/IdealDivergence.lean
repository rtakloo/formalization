import Manin.FieldCounts
import Mathlib.Analysis.Normed.Group.Tannery

/-! §6. Positive linear growth forces divergence of reciprocal ideal
norms, by dominated convergence on the counting measure. -/
namespace Manin
open Filter Topology
open scoped NumberField nonZeroDivisors

variable {E : Type*} [Field E] [NumberField E] {q : (Ideal (𝓞 E))⁰}

theorem ideal_density_zero_of_summable
    (hs : Summable (fun I : PrimeToIdeal q => (idealNorm I)⁻¹)) :
    Tendsto (fun X : ℝ => ((normWindow q X).card : ℝ) / X) atTop (𝓝 0) := by
  classical
  let f := fun X : ℝ => fun I : PrimeToIdeal q => if I ∈ normWindow q X then X⁻¹ else 0
  have hp (I : PrimeToIdeal q) : Tendsto (fun X => f X I) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (idealNorm I)] with X hX
    exact (if_pos ((mem_normWindow q X I).mpr hX)).symm
  have hb : ∀ᶠ X in atTop, ∀ I, ‖f X I‖ ≤ (idealNorm I)⁻¹ := by
    refine Eventually.of_forall fun X I => ?_
    have hi : 0 < idealNorm I := zero_lt_one.trans_le (one_le_idealNorm I)
    unfold f
    split
    next h =>
      have hX := (mem_normWindow q X I).mp h
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hi.le.trans hX))]
      simpa only [one_div] using one_div_le_one_div_of_le hi hX
    next => rw [norm_zero]; exact inv_nonneg.mpr hi.le
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hs hp hb
  rw [tsum_zero] at ht
  refine ht.congr fun X => ?_
  change (∑' I, f X I) = _
  rw [tsum_eq_sum (s := normWindow q X) (fun I hI => if_neg hI)]
  simp only [f, Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

theorem ideal_reciprocals_diverge {α : ℝ} (h : FieldCountInput q α)
    (hp : 0 < rayResidue q α) :
    ¬ Summable (fun I : PrimeToIdeal q => (idealNorm I)⁻¹) := by
  intro hs
  exact hp.ne' (tendsto_nhds_unique (tendsto_field_count h) (ideal_density_zero_of_summable hs))

end Manin
