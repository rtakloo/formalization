import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Lemma 6.3. The normal coordinate carries the additive Haar measure normalized
on the entire compact ring. No global measurable-space instance is installed. -/

namespace Manin

open MeasureTheory TopologicalSpace

variable (p : ℕ) [Fact p.Prime]

/-- The Haar probability in a given Borel measurable structure. -/
noncomputable def padicHaar [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] : Measure ℤ_[p] :=
  Measure.addHaarMeasure (⊤ : PositiveCompacts ℤ_[p])

theorem padic_haar_probability [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    IsProbabilityMeasure (padicHaar p) := by
  exact ⟨Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts ℤ_[p]))⟩

theorem padic_haar_addHaar [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    (padicHaar p).IsAddHaarMeasure := by
  unfold padicHaar
  infer_instance

/-- The measurable structure, translation law and normalization needed
for the normal coordinate of a raw product chart. -/
theorem exists_padic_haar_probability :
    ∃ (_ : MeasurableSpace ℤ_[p]), BorelSpace ℤ_[p] ∧ MeasurableAdd ℤ_[p] ∧
      ∃ σ : Measure ℤ_[p], σ.IsAddHaarMeasure ∧ σ.IsAddLeftInvariant ∧
        IsProbabilityMeasure σ := by
  letI : MeasurableSpace ℤ_[p] := borel _
  letI : BorelSpace ℤ_[p] := ⟨rfl⟩
  haveI := padic_haar_addHaar p
  exact ⟨inferInstance, inferInstance, inferInstance, padicHaar p, inferInstance,
    inferInstance, padic_haar_probability p⟩

end Manin
