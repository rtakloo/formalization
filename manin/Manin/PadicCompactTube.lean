import Manin.PadicCompact

/-! Lemma 6.2. A compact open tube on the open orbit. -/
namespace Manin
open MeasureTheory Set

variable {p d : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {D P : Type*} [TopologicalSpace D] [T2Space D] [MeasurableSpace D] [OpensMeasurableSpace D]
    [Finite P] {μ : Measure D} [μ.IsOpenPosMeasure] {U : Set D}
    {A : P → Set D} {S : P → Set ℤ_[p]}
    {c : P → PadicTangents p d × ℤ_[p] → D} {L : P → D → PadicTangents p d × ℤ_[p]}

theorem padic_compact_open_tube (hU : U = ⋃ i, padicContact (A i) (L i))
    (ha : ∀ i, IsOpen (A i)) (hl : ∀ i, ContinuousOn (fun x => (L i x).2) (A i))
    (hc : ∀ i, ContinuousOn (c i) (univ ×ˢ padicOrderOne p))
    (h : ∀ i, PadicDisk μ (A i) (padicTangentMeasure (padicHaar p) d)
      (padicHaar p) (c i) (L i) (S i)) :
    IsCompact U ∧ IsOpen U := by
  haveI := padic_zero_fiber_compact p
  haveI := padic_haar_probability p
  have ho (i : P) : IsOpen (padicContact (A i) (L i)) :=
    (hl i).isOpen_inter_preimage (ha i) (padic_order_one_clopen p).2
  rw [hU]
  exact ⟨isCompact_iUnion fun i => padic_contact_compact (h i) (ho i) (hc i),isOpen_iUnion ho⟩

end Manin
