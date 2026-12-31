import Manin.LocalMass
import Manin.LocalTopology
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Lemma 6.2. Normalize the additive measure on the whole compact
integer ring. The topology supplies measurability at both precisions. -/
namespace Manin
open MeasureTheory TopologicalSpace Set

variable {O k : Type*} [CommRing O] [IsDomain O] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] [T2Space O] [MeasurableSpace O] [BorelSpace O]
    [Field k] [Fintype k] {π : O} {d : ℕ} {r : O →+* k}

noncomputable def localIntegerHaar (O : Type*) [CommRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O] [MeasurableSpace O] [BorelSpace O] :
    Measure O := Measure.addHaarMeasure (⊤ : PositiveCompacts O)

omit [IsDomain O] in
theorem local_integer_probability : IsProbabilityMeasure (localIntegerHaar O) :=
  ⟨Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts O))⟩

omit [IsDomain O] in
theorem local_integer_haar : (localIntegerHaar O).IsAddHaarMeasure := by
  unfold localIntegerHaar
  infer_instance

variable (hr : Function.Surjective r) (hπ : π ≠ 0) (hk : ∀ x, r x = 0 ↔ π ∣ x)
include hr hπ hk

theorem local_haar_shell :
    (localIntegerHaar O).real {x | π ∣ x ∧ ¬ π ^ 2 ∣ x} =
      ((Fintype.card k : ℝ) - 1) / (Fintype.card k : ℝ) ^ 2 := by
  haveI := local_integer_haar (O := O)
  haveI := local_integer_probability (O := O)
  exact local_shell_measureReal _ hr (fun a => (local_fiber_isClopen hr hk a).2.measurableSet)
    hπ hk (local_square_isClopen hr hπ hk).2.measurableSet

theorem local_haar_contact (hd : 1 ≤ d) :
    (localContactMeasure (localIntegerHaar O) r π d).real univ =
      ((Fintype.card k : ℝ) - 1) / (Fintype.card k : ℝ) ^ (d + 1) := by
  haveI := local_integer_haar (O := O)
  haveI := local_integer_probability (O := O)
  exact local_contact_measureReal _ hr (fun a => (local_fiber_isClopen hr hk a).2.measurableSet)
    hπ hk (local_square_isClopen hr hπ hk).2.measurableSet hd

end Manin
