import Manin.LocalFiber
import Manin.ContactTube
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! Lemma 6.2. Product chart over any finite residue field.
The metric measure is the uncorrected single-place measure. -/
namespace Manin
open MeasureTheory Set

variable {O k : Type*} [CommRing O] [IsDomain O] [MeasurableSpace O] [MeasurableAdd O]
    [Field k] [Fintype k] {π : O} {d : ℕ} {r : O →+* k}
    (σ : Measure O) [σ.IsAddLeftInvariant] [IsProbabilityMeasure σ]
    (hr : Function.Surjective r) (hm : ∀ a, MeasurableSet {x | r x = a})
    (hπ : π ≠ 0) (hker : ∀ x, r x = 0 ↔ π ∣ x)
    (hm2 : MeasurableSet {x | π ^ 2 ∣ x})

noncomputable def localContactMeasure (σ : Measure O) (r : O →+* k) (π : O) (d : ℕ) :
    Measure ((Fin (d - 1) → O) × O) :=
  (Measure.pi (fun _ : Fin (d - 1) => σ.restrict {x | r x = 0})).prod
    (σ.restrict {x | π ∣ x ∧ ¬ π ^ 2 ∣ x})

include hr hm hπ hker hm2

theorem local_contact_measureReal (hd : 1 ≤ d) :
    (localContactMeasure σ r π d).real univ =
      ((Fintype.card k : ℝ) - 1) / (Fintype.card k : ℝ) ^ (d + 1) := by
  rw [localContactMeasure,measureReal_def,← univ_prod_univ,Measure.prod_prod,Measure.pi_univ,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    ENNReal.toReal_mul,ENNReal.toReal_pow]
  change (σ.real {x | r x = 0}) ^ (d - 1) * σ.real {x | π ∣ x ∧ ¬ π ^ 2 ∣ x} = _
  rw [local_fiber_measureReal σ hr hm,local_shell_measureReal σ hr hm hπ hker hm2,
    div_pow,one_pow,div_mul_div_comm,one_mul,← pow_add,show d - 1 + 2 = d + 1 by omega]

variable {X Z I B : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {z : X → Z} {a : Z → I} {w : Z → B}
    {e : I → B} {T : Finset I}

theorem local_contact_relative (hd : 1 ≤ d) (hz : IsLocallyConstant z) (hne : μ univ ≠ 0)
    (h : ∀ i ∈ T, ∃ c : (Fin (d - 1) → O) × O → X,
      Measurable c ∧ (localContactMeasure σ r π d).map c = μ.restrict (contactTubeFiber z a w e i)) :
    IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ((μ univ)⁻¹ • μ).real (contactTube z a w e T) =
      (T.card : ℝ) * ((Fintype.card k : ℝ) - 1) /
        ((Fintype.card k : ℝ) ^ (d + 1) * μ.real univ) := by
  apply relative_mass_contactTube hne
  apply measureReal_contactTube hz
  intro i hi
  obtain ⟨c,hc,he⟩ := h i hi
  rw [← measureReal_restrict_apply_univ, ← he,measureReal_def,Measure.map_apply hc .univ,
    preimage_univ, ← measureReal_def]
  exact local_contact_measureReal σ hr hm hπ hker hm2 hd

end Manin
