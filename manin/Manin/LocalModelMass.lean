import Manin.LocalHaar
import Manin.LocalChart

/-! Lemma 6.2. Relative tube mass from full reduction charts and their
metric frame. The exceptional second residue detects order at least two. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal

variable {O k : Type*} [CommRing O] [IsDomain O] [TopologicalSpace O] [IsTopologicalRing O]
    [CompactSpace O] [T2Space O] [MeasurableSpace O] [BorelSpace O]
    [Field k] [Fintype k] {π : O} {d : ℕ} {r : O →+* k}
    {X Z I B : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {z : X → Z} {a : Z → I} {w : Z → B}
    {e : I → B} {T : Finset I}

def LocalModelDisk (σ : Measure O) (r : O →+* k) (π : O) (d : ℕ)
    (μ : Measure X) (z : X → Z) (a : Z → I) (w : Z → B) (e : I → B) (i : I) : Prop :=
  ∃ (c : (Fin (d - 1) → O) × O → X) (f : (Fin (d - 1) → O) × O → ℝ≥0∞),
    Measurable c ∧ ((localDiskMeasure σ r d).withDensity f).map c = μ.restrict {x | a (z x) = i} ∧
    (∀ q ∈ localDiskDomain r d, f q = 1) ∧
    (∀ q ∈ localDiskDomain r d, a (z (c q)) = i ∧ (w (z (c q)) = e i ↔ π ^ 2 ∣ q.2))

theorem local_model_mass (hr : Function.Surjective r) (hπ : π ≠ 0)
    (hk : ∀ x, r x = 0 ↔ π ∣ x) (hd : 1 ≤ d)
    (hz : IsLocallyConstant z) (hne : μ univ ≠ 0)
    (h : ∀ i ∈ T, LocalModelDisk (localIntegerHaar O) r π d μ z a w e i) :
    IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ((μ univ)⁻¹ • μ).real (contactTube z a w e T) =
        (T.card : ℝ) * ((Fintype.card k : ℝ) - 1) /
          ((Fintype.card k : ℝ) ^ (d + 1) * μ.real univ) := by
  haveI := local_integer_haar (O := O)
  haveI := local_integer_probability (O := O)
  have hm := fun t => (local_fiber_isClopen hr hk t).2.measurableSet
  have hm2 := (local_square_isClopen hr hπ hk).2.measurableSet
  refine local_contact_relative (localIntegerHaar O) hr hm hπ hk hm2 hd hz hne ?_
  intro i hi
  obtain ⟨c,f,hc,hμ,hf,ht⟩ := h i hi
  have hT : MeasurableSet (contactTubeFiber z a w e i) :=
    (hz {b | a b = i ∧ w b ≠ e i}).measurableSet
  refine ⟨c,hc,local_contact_map (hm 0) hk hm2 hc hT (fun _ hx => hx.1) hμ hf ?_⟩
  intro q hq
  exact (and_iff_right (ht q hq).1).trans (not_congr (ht q hq).2)

end Manin
