import Manin.PadicOrder

/-! §6. Removing the boundary section from the normal residue disk
does not change the measure. -/

namespace Manin

open MeasureTheory Set

noncomputable def padicPunctured (p : ℕ) [Fact p.Prime] : Set ℤ_[p] :=
  {x | PadicInt.toZMod x = 0 ∧ x ≠ 0}

theorem padicPunctured_open (p : ℕ) [Fact p.Prime] : IsOpen (padicPunctured p) := by
  have he : padicPunctured p = {x : ℤ_[p] | ‖x‖ < 1} ∩ {0}ᶜ := by
    ext x
    simp only [padicPunctured, mem_setOf_eq, mem_inter_iff, mem_compl_iff,
      mem_singleton_iff, padic_zero_iff_dvd, PadicInt.norm_lt_one_iff_dvd, ne_eq]
  rw [he]
  exact (isOpen_lt continuous_norm continuous_const).inter isClosed_singleton.isOpen_compl

theorem padicPunctured_measurable (p : ℕ) [Fact p.Prime]
    [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] :
    MeasurableSet (padicPunctured p) :=
  (padicPunctured_open p).measurableSet

theorem padicOrderOne_subset_punctured (p : ℕ) [Fact p.Prime] :
    padicOrderOne p ⊆ padicPunctured p := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rintro rfl
  exact hx.2 (map_zero _)

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (σ : Measure ℤ_[p]) [IsFiniteMeasure σ] [σ.IsAddLeftInvariant]

theorem padic_zero_mass : σ {(0 : ℤ_[p])} = 0 := by
  by_contra hn
  letI : Infinite ℤ_[p] := Infinite.of_injective Nat.cast Nat.cast_injective
  apply measure_ne_top σ univ
  refine Set.infinite_univ.meas_eq_top ⟨σ {0}, hn, fun x _ => ?_⟩
  have he : (fun y => x + y) ⁻¹' {x} = {(0 : ℤ_[p])} := by ext y; simp
  exact le_of_eq (he ▸ measure_preimage_add σ x {x})

theorem padicPunctured_restrict :
    σ.restrict (padicPunctured p) = σ.restrict {x | PadicInt.toZMod x = 0} := by
  apply Measure.restrict_congr_set
  have hn : ∀ᵐ x ∂σ, x ≠ 0 := by
    simpa only [ae_iff, ne_eq, not_not, Set.setOf_eq_eq_singleton] using padic_zero_mass σ
  filter_upwards [hn] with x hx
  exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

end Manin
