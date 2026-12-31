import Manin.PadicCellMass

/-! Lemma 6.3. Put the transverse measure on the actual zero residue
fibers, so that all points in the chart have the required reduction. -/

namespace Manin
open MeasureTheory Set
open scoped ENNReal

abbrev PadicZeroFiber (p : ℕ) [Fact p.Prime] := {x : ℤ_[p] // PadicInt.toZMod x = 0}

variable {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] (σ : Measure ℤ_[p])

noncomputable def padicTransverse (d : ℕ) : Measure (Fin (d - 1) → PadicZeroFiber p) :=
  (p : ℝ≥0∞)⁻¹ • Measure.pi
    (fun _ : Fin (d - 1) => σ.comap (Subtype.val : PadicZeroFiber p → ℤ_[p]))

variable [IsProbabilityMeasure σ]

theorem padicTransverse_finite (d : ℕ) : IsFiniteMeasure (padicTransverse σ d) := by
  apply Measure.smul_finite
  exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)

theorem padicTransverse_sFinite (d : ℕ) : SFinite (padicTransverse σ d) := by
  letI := padicTransverse_finite σ d
  infer_instance

variable [OpensMeasurableSpace ℤ_[p]]

theorem padicTransverse_map (d : ℕ) :
    (padicTransverse σ d).map (fun y i => (y i : ℤ_[p])) =
      (p : ℝ≥0∞)⁻¹ • Measure.pi
        (fun _ : Fin (d - 1) => σ.restrict {x | PadicInt.toZMod x = 0}) := by
  have he : MeasurePreserving (Subtype.val : PadicZeroFiber p → ℤ_[p])
      (σ.comap Subtype.val) (σ.restrict {x | PadicInt.toZMod x = 0}) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe (padic_fiber_measurable _) σ⟩
  rw [padicTransverse, Measure.map_smul]
  exact congrArg ((p : ℝ≥0∞)⁻¹ • ·) (measurePreserving_pi
    (fun _ : Fin (d - 1) => σ.comap (Subtype.val : PadicZeroFiber p → ℤ_[p]))
    (fun _ => σ.restrict {x | PadicInt.toZMod x = 0})
    (f := fun _ => Subtype.val) (fun _ => he)).map_eq

theorem padicTransverse_mass [MeasurableAdd ℤ_[p]] [σ.IsAddLeftInvariant]
    {d : ℕ} (hd : 1 ≤ d) : (padicTransverse σ d).real univ = 1 / (p : ℝ) ^ d := by
  have hm : Measurable (fun (y : Fin (d - 1) → PadicZeroFiber p) i => (y i : ℤ_[p])) :=
    measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have h := padic_transverse_mass σ hd
  rw [← padicTransverse_map, measureReal_def, Measure.map_apply hm .univ, preimage_univ] at h
  exact h

end Manin
