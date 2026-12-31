import Manin.PadicFibers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Lemma 6.2. In a normal residue disk the change of variable x = p w
contributes exactly the inverse residue cardinality. -/

namespace Manin

open MeasureTheory Set
open scoped ENNReal

theorem padic_scale_range (p : ℕ) [Fact p.Prime] :
    range (fun w : ℤ_[p] => p * w) = {x | PadicInt.toZMod x = 0} := by
  ext x
  rw [mem_setOf_eq, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩

theorem padic_scale_embedding (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : MeasurableEmbedding (fun w : ℤ_[p] => p * w) := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ((continuous_const.mul continuous_id).isClosedEmbedding
    (fun _ _ h => mul_left_cancel₀ hp h)).measurableEmbedding

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (σ : Measure ℤ_[p]) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]

theorem padic_scale_zero_fiber :
    ((p : ℝ≥0∞)⁻¹ • σ).map (fun w : ℤ_[p] => p * w) =
      σ.restrict {x | PadicInt.toZMod x = 0} := by
  let j : ℤ_[p] → ℤ_[p] := fun w => p * w
  have hj : MeasurableEmbedding j := padic_scale_embedding p
  haveI : (σ.comap j).IsAddLeftInvariant := by
    refine (forall_measure_preimage_add_iff _).mp ?_
    intro g s _
    have he : j '' ((fun x => g + x) ⁻¹' s) = (fun x => j g + x) ⁻¹' (j '' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨g + y, hy, mul_add _ _ _⟩
      · rintro ⟨y, hy, he⟩
        refine ⟨y - g, ?_, ?_⟩
        · change g + (y - g) ∈ s
          rwa [add_sub_cancel]
        · change j y = j g + x at he
          change (p : ℤ_[p]) * (y - g) = x
          rw [mul_sub, show (p : ℤ_[p]) * y = p * g + x from he, add_sub_cancel_left]
    rw [hj.comap_apply, hj.comap_apply, he, measure_preimage_add]
  have hmass : σ.comap j univ = (p : ℝ≥0∞)⁻¹ := by
    rw [hj.comap_apply, image_univ, show range j = _ from padic_scale_range p]
    have hf := padic_full_fiber_measureReal σ (0 : ZMod p)
    rw [measureReal_univ_eq_one, one_div] at hf
    have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_natCast] using congrArg ENNReal.ofReal hf
  have h := Measure.isAddLeftInvariant_eq_smul (σ.comap j) σ
  rw [h, Measure.coe_nnreal_smul_apply, measure_univ, mul_one] at hmass
  have he : σ.comap j = (p : ℝ≥0∞)⁻¹ • σ := by
    ext s _
    rw [h, Measure.coe_nnreal_smul_apply, hmass, Measure.smul_apply, smul_eq_mul]
  change ((p : ℝ≥0∞)⁻¹ • σ).map j = _
  rw [← he, hj.map_comap, show range j = _ from padic_scale_range p]

end Manin
