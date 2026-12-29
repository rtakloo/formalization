import HilbertMixedIdeleBorel

/-! §25. The positive real normalization window has nonzero finite Haar mass. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory
open scoped ENNReal
attribute [local instance] mixedUnitBorel mixedUnitCountable

theorem mixed_real_window (ρ : Measure ℝˣ) [ρ.IsHaarMeasure] :
    ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) ≠ 0 ∧ ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) ≠ ∞ := by
  have ho : IsOpen (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) := isOpen_Ioo.preimage Units.continuous_val
  have hn : (Units.val ⁻¹' Set.Ioo (1:ℝ) 2).Nonempty := by
    refine ⟨Units.mk0 (3/2:ℝ) (by norm_num),?_⟩
    change (3/2:ℝ) ∈ Set.Ioo 1 2
    norm_num
  refine ⟨(ho.measure_pos ρ hn).ne',?_⟩
  have hc : IsCompact (Units.val ⁻¹' Set.Icc (1:ℝ) 2) := by
    rw [Units.isEmbedding_val₀.isCompact_iff,Set.image_preimage_eq_of_subset]
    · exact isCompact_Icc
    intro x hx
    exact ⟨Units.mk0 x (lt_of_lt_of_le zero_lt_one hx.1).ne',rfl⟩
  exact (lt_of_le_of_lt (measure_mono (Set.preimage_mono Set.Ioo_subset_Icc_self))
    hc.measure_lt_top).ne

end QuadraticTwists.Hilbert.Hecke
