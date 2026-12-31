import Manin.LocalAtlas

/-! Lemma 6.2. The normalized tube formula from individual full-fiber
measure comparisons and locally constant reductions. -/
namespace Manin
open MeasureTheory Set
open scoped ENNReal
variable {O k X J : Type*} [CommRing O] [IsDomain O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O] [SecondCountableTopology O]
    [MeasurableSpace O] [BorelSpace O] [Field k] [Fintype k]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype J]
    {r : O →+* k} {π : O} {d : ℕ} {μ : Measure X} [IsFiniteMeasure μ]
    {V : J → Set X} {Z : J → Type*} {z : ∀ i, ↥(V i) → Z i}

theorem local_atlas_mass (hr : Function.Surjective r) (hπ : π ≠ 0)
    (hk : ∀ x, r x = 0 ↔ π ∣ x) (hd : 1 ≤ d) (hne : μ univ ≠ 0)
    (hv : ∀ i, IsClopen (V i)) (hdis : Pairwise fun i j => Disjoint (V i) (V j))
    (hz : ∀ i, IsLocallyConstant (z i)) (bad : ∀ i, Z i → Prop)
    (h : ∀ i, ∃ (E : ↥(localDiskDomain r d) ≃ₜ ↥(V i)) (ρ : ↥(localDiskDomain r d) → ℝ≥0∞),
      (∀ q, bad i (z i (E q)) ↔ π ^ 2 ∣ q.val.2) ∧ (∀ q, ρ q = 1) ∧
      (((localDiskProduct (localIntegerHaar O) d).comap
        (Subtype.val : ↥(localDiskDomain r d) → _)).withDensity ρ).map
        (fun q => (E q : X)) = μ.restrict (V i)) :
    IsClopen (localContacts V z bad) ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ((μ univ)⁻¹ • μ).real (localContacts V z bad) =
        (Fintype.card J : ℝ) * ((Fintype.card k : ℝ) - 1) /
          ((Fintype.card k : ℝ) ^ (d + 1) * μ.real univ) := by
  obtain ⟨f,hf,hm,ho⟩ := exists_local_gluing hv hdis z hz
  rw [local_contacts_eq hm ho bad]
  refine ⟨isClopen_contactTube hf,?_⟩
  have ht : (localTags J).card = Fintype.card J := by
    rw [localTags,Finset.card_map,Finset.card_univ]
  rw [← ht]
  apply local_model_mass hr hπ hk hd hf hne
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨E,ρ,h₂,hρ,hlaw⟩ := h i
  exact local_disk_of_tag (local_fiber_isClopen hr hk 0).2.measurableSet hm ho bad i
    (hv i).2.measurableSet E h₂ hρ hlaw

end Manin
